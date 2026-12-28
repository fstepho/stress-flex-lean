module

public import StressFlex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.FieldSimp

/-! # The prism and simplex family in dimension k + 3

The apex may move in the last k + 1 coordinates. The prism is fixed,
and the complementary simplex has vertices minus the all-ones vector
and the k coordinate vectors. For k = 1 these are the two poles.
-/

@[expose] public section
noncomputable section
namespace StressFlex.Family
open Matrix

abbrev Pole (k : ℕ) := Fin (k + 1)
abbrev Vertex (k : ℕ) := Fin 6 ⊕ Pole k
abbrev PolePair (k : ℕ) := {ij : Pole k × Pole k // 2 ≤ k ∧ ij.1 < ij.2}
abbrev Edge (k : ℕ) := Fin 9 ⊕ (Fin 6 × Pole k) ⊕ PolePair k

variable {k : ℕ}

theorem size (k : ℕ) : Fintype.card (Vertex k) = (k + 3) + 4 := by
  simp [Vertex, Pole]
  omega

def block (x : Vec 3) (y : Vec k) : Vec (k + 3) :=
  vecCons (x 0) (vecCons (x 1) (vecCons (x 2) y))

theorem block_dot (x z : Vec 3) (y h : Vec k) :
    block x y ⬝ᵥ block z h = x ⬝ᵥ z + y ⬝ᵥ h := by
  simp [block, vec3_dotProduct, add_assoc]

theorem vec_ext {x y : Vec (k + 3)} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) (h₂ : x 2 = y 2)
    (h : ∀ i : Fin k, x i.succ.succ.succ = y i.succ.succ.succ) : x = y := by
  funext i
  exact Fin.cases h₀ (Fin.cases h₁ (Fin.cases h₂ h)) i

def prism : Fin 6 → Vec 3 :=
  ![![1,0,1], ![0,1,1], ![-1,-1,1], ![1,0,-1], ![0,1,-1], ![-1,-1,-1]]

def b (j : Pole k) : Vec k :=
  Fin.cases (fun _ => -1) (fun i l => if i = l then 1 else 0) j

def p : Vertex k → Vec (k + 3) :=
  Sum.elim (fun i => block (prism i) 0) (fun j => block ![0,0,1/2] (b j))

def shifted (z : ℝ) (h : Vec k) (i : Vertex k) := p i - block ![0,0,z] h

def src : Fin 9 → Fin 6 := ![0,1,0, 3,4,3, 0,1,2]
def dst : Fin 9 → Fin 6 := ![1,2,2, 4,5,5, 3,4,5]
def s : Edge k → Vertex k :=
  Sum.elim (fun e => .inl (src e))
    (Sum.elim (fun ij => .inl ij.1) (fun ij => .inr ij.val.1))
def t : Edge k → Vertex k :=
  Sum.elim (fun e => .inl (dst e))
    (Sum.elim (fun ij => .inr ij.2) (fun ij => .inr ij.val.2))

def index : Vertex k → ℕ := Sum.elim Fin.val (fun j => 6 + j.val)

theorem ordered (e : Edge k) : index (s e) < index (t e) := by
  rcases e with (e | ⟨i,j⟩ | ⟨⟨i,j⟩, _, h⟩)
  · exact (show ∀ e, src e < dst e by decide) e
  · exact lt_of_lt_of_le i.isLt (Nat.le_add_right 6 j.val)
  · exact Nat.add_lt_add_left h 6

theorem no_duplicates (e f : Edge k) (hs : s e = s f) (ht : t e = t f) : e = f := by
  have hg : ∀ i j, src i = src j → dst i = dst j → i = j := by decide
  rcases e with (i | ⟨i,j⟩ | ⟨⟨i,j⟩, hi⟩) <;>
    rcases f with (l | ⟨l,m⟩ | ⟨⟨l,m⟩, hl⟩) <;> simp [s, t] at hs ht ⊢
  · exact hg i l hs ht
  · exact ⟨hs, ht⟩
  · exact ⟨hs, ht⟩

def twist : Fin 6 → Vec 3 := ![![0,1,0], ![-1,0,0], ![1,-1,0], 0,0,0]
def v : Vertex k → Vec (k + 3) :=
  Sum.elim (fun i => block (twist i) 0) (fun _ => 0)

def sign : Fin 6 → ℝ := ![1,-1,0,-1,1,0]
def a : Vertex k → ℝ := Sum.elim (fun i => -2 * sign i) (fun _ => 0)

/-- Affine coordinates in the pole simplex, also defined outside it. -/
def α (h : Vec k) (j : Pole k) : ℝ :=
  (1 - ∑ l, h l) / ((k : ℝ) + 1) + Fin.cases 0 h j

theorem sum_α (h : Vec k) : ∑ j, α h j = 1 := by
  simp [α, Fin.sum_univ_succ, Finset.sum_add_distrib]
  field_simp
  ring

theorem moment (h : Vec k) (l : Fin k) : ∑ j, α h j * b j l = h l := by
  simp [Fin.sum_univ_succ, b, mul_ite, α]

def prismWeight (z : ℝ) : Fin 9 → ℝ := ![0,0,0,0,0,0,1/2-z,z-1/2,0]
def weights (z : ℝ) (h : Vec k) : Edge k → ℝ :=
  Sum.elim (prismWeight z)
    (Sum.elim (fun ij => 2 * sign ij.1 * α h ij.2) (fun _ => 0))

set_option maxHeartbeats 1500000 in
theorem axial_flex (z : ℝ) (h : Vec k) : Flex s t (shifted z h) v := by
  constructor
  · rintro (i | j)
    · fin_cases i <;> norm_num [shifted, p, v, prism, twist, sub_dotProduct, block_dot,
        vec3_dotProduct]
    · simp [v]
  · rintro (e | ⟨i,j⟩ | ij)
    · simp only [shifted, sub_sub_sub_cancel_right]
      fin_cases e <;> norm_num [s, t, src, dst, p, v, prism, twist, sub_dotProduct,
        dotProduct_sub, block_dot, vec3_dotProduct]
    · simp only [shifted, sub_sub_sub_cancel_right]
      fin_cases i <;> norm_num [s, t, p, v, prism, twist, sub_dotProduct, dotProduct_sub,
        block_dot, vec3_dotProduct, dotProduct_neg]
    · simp [s, t, v]

/-- The cross bars act on a prism vertex as a single force directed
towards the affine combination of the poles specified by the apex. -/
private theorem cross_force (i : Fin 6) (h : Vec k) :
    (∑ j : Pole k, (2 * sign i * α h j) • (p (.inr j) - p (.inl i))) =
      (2 * sign i) • (block ![0,0,1/2] h - p (.inl i)) := by
  have hp : ∑ j : Pole k, α h j • p (.inr j) = block ![0,0,1/2] h := by
    apply vec_ext <;> try intro l
    all_goals simp [Finset.sum_apply, p, block, ← Finset.sum_mul, sum_α, moment]
  simp_rw [mul_smul (2 * sign i)]
  rw [← Finset.smul_sum]
  simp only [smul_sub, Finset.sum_sub_distrib, hp, ← Finset.sum_smul, sum_α, one_smul]

set_option maxHeartbeats 2500000 in
theorem axial_stress (z : ℝ) (h : Vec k) : Stress s t (shifted z h) (weights z h) a := by
  intro i
  simp only [shifted, sub_sub_sub_cancel_right, Fintype.sum_sum_type, Fintype.sum_prod_type]
  cases i with
  | inl i =>
    rw [Finset.sum_comm]
    simp [s, t, weights, ite_smul, cross_force]
    fin_cases i <;> norm_num [src, dst, prismWeight, a, sign, Fin.sum_univ_succ] <;>
      apply vec_ext
    all_goals try intro l
    all_goals norm_num [p, prism, block]
    all_goals ring
  | inr j =>
    simp [s, t, weights, a, ite_smul]
    apply vec_ext <;> try intro l
    all_goals norm_num [Fin.sum_univ_succ, p, sign, prism, block]

theorem discrepancy (k : ℕ) :
    defect (a (k := k)) v = block ![-2,-2,0] 0 := by
  apply vec_ext <;> try intro l
  all_goals norm_num [defect, Fintype.sum_sum_type, a, sign, v, twist, Fin.sum_univ_succ, block]

theorem failure (k : ℕ) : defect (a (k := k)) v ≠ 0 := by
  intro he
  rw [discrepancy] at he
  have h := congrFun he 0
  norm_num [block] at h

theorem shifted_zero : shifted 0 (0 : Vec k) = p := by
  have h : block ![0,0,0] (0 : Vec k) = 0 := by
    apply vec_ext <;> try intro l
    all_goals simp [block]
  funext i
  simp [shifted, h]

theorem flex (k : ℕ) : Flex s t (p (k := k)) v := by
  simpa only [shifted_zero] using axial_flex 0 (0 : Vec k)

theorem stress (k : ℕ) : Stress s t (p (k := k)) (weights 0 0) a := by
  simpa only [shifted_zero] using axial_stress 0 (0 : Vec k)

theorem nontrivial (z : ℝ) (h : Vec k) (L : Vec (k + 3) →ₗ[ℝ] Vec (k + 3)) :
    ¬∀ i, v i = L (shifted z h i) := by
  intro he
  apply failure k
  unfold defect
  simp_rw [he, ← map_smul]
  rw [← map_sum, (axial_stress z h).apex, map_zero]

end StressFlex.Family

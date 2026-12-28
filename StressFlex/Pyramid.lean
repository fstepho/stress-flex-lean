module

public import StressFlex.Family
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Linarith

/-! # Exterior examples on d + 2 vertices, d = k + 3

The square pyramid has base vertices (++), (+−), (−+), (−−) and tip N,
in this order. The cone point (0,2,1) has been translated to zero.
Each extra dimension adds one vertex, the new coordinate vector.
-/

@[expose] public section
noncomputable section
namespace StressFlex.Pyramid
open Matrix
open Family (block block_dot vec_ext)

abbrev Vertex (k : ℕ) := Fin 5 ⊕ Fin k
abbrev Pair (k : ℕ) := {ij : Fin k × Fin k // ij.1 < ij.2}
abbrev Edge (k : ℕ) := Fin 8 ⊕ (Fin 5 × Fin k) ⊕ Pair k
variable {k : ℕ}

theorem size (k : ℕ) : Fintype.card (Vertex k) = (k + 3) + 2 := by
  simp [Vertex]
  omega

def src : Fin 8 → Fin 5 := ![0,0,1,2, 0,1,2,3]
def dst : Fin 8 → Fin 5 := ![1,2,3,3, 4,4,4,4]
def s : Edge k → Vertex k :=
  Sum.elim (fun e => .inl (src e))
    (Sum.elim (fun ij => .inl ij.1) (fun ij => .inr ij.val.1))
def t : Edge k → Vertex k :=
  Sum.elim (fun e => .inl (dst e))
    (Sum.elim (fun ij => .inr ij.2) (fun ij => .inr ij.val.2))

def index : Vertex k → ℕ := Sum.elim Fin.val (fun j => 5 + j.val)

theorem ordered (e : Edge k) : index (s e) < index (t e) := by
  rcases e with (e | ⟨i,j⟩ | ⟨⟨i,j⟩, h⟩)
  · exact (show ∀ e, src e < dst e by decide) e
  · exact lt_of_lt_of_le i.isLt (Nat.le_add_right 5 j.val)
  · exact Nat.add_lt_add_left h 5

theorem no_duplicates (e f : Edge k) (hs : s e = s f) (ht : t e = t f) : e = f := by
  have hg : ∀ i j, src i = src j → dst i = dst j → i = j := by decide
  rcases e with (i | ⟨i,j⟩ | ⟨⟨i,j⟩, hi⟩) <;>
    rcases f with (l | ⟨l,m⟩ | ⟨⟨l,m⟩, hl⟩) <;> simp [s, t] at hs ht ⊢
  · exact hg i l hs ht
  · exact ⟨hs, ht⟩
  · exact ⟨hs, ht⟩

def q : Fin 5 → Vec 3 :=
  ![![1,-1,-1], ![1,-3,-1], ![-1,-1,-1], ![-1,-3,-1], ![0,-2,0]]

def unit (i : Fin k) : Vec k := fun j => if i = j then 1 else 0

def p : Vertex k → Vec (k + 3) :=
  Sum.elim (fun i => block (q i) 0) (fun j => block 0 (unit j))

def v : Vertex k → Vec (k + 3) :=
  Sum.elim (fun i => block (![![1,0,1], 0, ![1,0,-1], 0, 0] i) 0) (fun _ => 0)

def w : Edge k → ℝ := Sum.elim ![-1,0,0,0, 1,-1,0,0] (fun _ => 0)
def a : Vertex k → ℝ := Sum.elim ![-1,1,0,0,-1] (fun _ => 0)

set_option maxHeartbeats 1000000 in
theorem flex (k : ℕ) : Flex s t (p (k := k)) v := by
  constructor
  · rintro (i | j)
    · fin_cases i <;> norm_num [p, v, q, block_dot, vec3_dotProduct]
    · simp [v]
  · rintro (e | ⟨i,j⟩ | ij)
    · fin_cases e <;> norm_num [s, t, src, dst, p, v, q, sub_dotProduct,
        dotProduct_sub, block_dot, vec3_dotProduct]
    · fin_cases i <;> norm_num [s, t, p, v, q, sub_dotProduct, dotProduct_sub,
        block_dot, vec3_dotProduct, dotProduct_neg]
    · simp [s, t, v]

set_option maxHeartbeats 1200000 in
theorem stress (k : ℕ) : Stress s t (p (k := k)) w a := by
  rintro (i | j)
  · fin_cases i <;> norm_num [Fintype.sum_sum_type, s, t, w, a, Fin.sum_univ_succ,
      src, dst] <;> apply vec_ext
    all_goals try intro l
    all_goals norm_num [p, q, block]
  · simp [Fintype.sum_sum_type, s, t, w, a]

theorem discrepancy (k : ℕ) : defect (a (k := k)) v = block ![-1,0,-1] 0 := by
  apply vec_ext <;> try intro l
  all_goals norm_num [defect, Fintype.sum_sum_type, a, v, Fin.sum_univ_succ, block]

theorem failure (k : ℕ) : defect (a (k := k)) v ≠ 0 := by
  intro he
  rw [discrepancy] at he
  have h := congrFun he 0
  norm_num [block] at h

/-! ## Position of the apex -/

private theorem dot_unit (x : Vec k) (j : Fin k) : x ⬝ᵥ unit j = x j := by
  simp [dotProduct, unit, mul_ite]

/-- No affine hyperplane contains the vertex set. -/
theorem full_dimension (c : Vec (k + 3)) (b : ℝ) (h : ∀ i, c ⬝ᵥ p i = b) : c = 0 := by
  have hb (i : Fin 5) := h (.inl i)
  have h₀ := hb 0
  have h₁ := hb 1
  have h₂ := hb 2
  have h₄ := hb 4
  simp [p, q, block, dotProduct, Fin.sum_univ_succ] at h₀ h₁ h₂ h₄
  have hz : b = 0 := by linarith
  apply vec_ext
  · simp; linarith
  · simp; linarith
  · simp; linarith
  · intro j
    simpa [p, block, unit, dotProduct, Fin.sum_univ_succ, mul_ite, hz] using h (.inr j)

theorem apex_exterior (k : ℕ) :
    (0 : Vec (k + 3)) ∉ convexHull ℝ (Set.range (p (k := k))) := by
  let c := block ![0,-1,0] (fun _ : Fin k => (1 : ℝ))
  have hs : Set.range p ⊆ {x | c ⬝ᵥ x ≥ 1} := by
    rintro _ ⟨(i | j), rfl⟩
    · fin_cases i <;> norm_num [c, p, block_dot, q, vec3_dotProduct]
    · simp [c, p, block_dot, dot_unit]
  have hc : Convex ℝ {x | c ⬝ᵥ x ≥ 1} := by
    intro x hx y hy a b ha hb he
    change 1 ≤ c ⬝ᵥ x at hx
    change 1 ≤ c ⬝ᵥ y at hy
    change 1 ≤ c ⬝ᵥ (a • x + b • y)
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith
  intro h
  have : 1 ≤ c ⬝ᵥ 0 := convexHull_min hs hc h
  norm_num at this

theorem no_radial_pair {i j : Vertex k} (ne : i ≠ j) (r : ℝ) : p i ≠ r • p j := by
  intro h
  rcases i with (i | i)
  · have hx := congrFun h 0
    have hy := congrFun h 1
    have hz := congrFun h 2
    clear h
    rcases j with (j | j)
    · fin_cases i <;> fin_cases j <;> norm_num [p, q, block] at * <;> linarith
    · fin_cases i <;> norm_num [p, q, block] at hy
  · have ht := congrFun h i.succ.succ.succ
    rcases j with (j | j)
    · simp [p, block, unit] at ht
    · have hne : j ≠ i := fun he => ne (by rw [he])
      simp [p, block, unit, hne] at ht

/-! ## Exactly two pairs are absent, the diagonals of the base square. -/

def Exposed (i j : Vertex k) : Prop :=
  ∃ c : Vec (k + 3), c ⬝ᵥ p i = c ⬝ᵥ p j ∧
    ∀ l, l ≠ i → l ≠ j → c ⬝ᵥ p l < c ⬝ᵥ p i

theorem Exposed.symm {i j : Vertex k} (h : Exposed i j) : Exposed j i := by
  obtain ⟨c, he, hm⟩ := h
  exact ⟨c, he.symm, fun l h₁ h₂ => (hm l h₂ h₁).trans_eq he⟩

private def normal : Fin 5 → Vec 3 :=
  ![![1,1,-2], ![1,-1,-2], ![-1,1,-2], ![-1,-1,-2], ![0,-1,2]]

private def pairNormal : Fin 8 → Vec 3 :=
  ![![1,0,0], ![0,1,-2], ![0,-1,0], ![-1,0,0],
    ![1,1,2], ![1,-1,2], ![-1,1,2], ![-1,-1,2]]

private theorem pos (i : Fin 5) : 0 < normal i ⬝ᵥ q i := by
  fin_cases i <;> norm_num [normal, q, vec3_dotProduct]

private theorem other (i j : Fin 5) (ne : j ≠ i) : normal i ⬝ᵥ q j < normal i ⬝ᵥ q i := by
  fin_cases i <;> fin_cases j <;> norm_num [normal, q, vec3_dotProduct] at *

private theorem extra_pair (i j : Fin k) : Exposed (.inr i) (.inr j) := by
  refine ⟨block 0 (fun l => if l = i ∨ l = j then 1 else 0), ?_, ?_⟩
  · simp [p, block_dot, dot_unit]
  · rintro (l | l) hi hj
    · simp [p, block_dot, dot_unit]
    · simp only [ne_eq, Sum.inr.injEq] at hi hj
      simp [p, block_dot, dot_unit, hi, hj]

theorem vertices (i : Vertex k) : Exposed i i := by
  rcases i with (i | i)
  · refine ⟨block (normal i) 0, rfl, ?_⟩
    rintro (j | j) ne _
    · simpa [p, block_dot] using other i j (fun h => ne (by rw [h]))
    · simpa [p, block_dot] using pos i
  · exact extra_pair i i

set_option maxHeartbeats 1500000 in
theorem edges (e : Edge k) : Exposed (s e) (t e) := by
  rcases e with (e | ⟨i,j⟩ | ⟨⟨i,j⟩, _⟩)
  · refine ⟨block (pairNormal e) (fun _ => -3), ?_, ?_⟩
    · fin_cases e <;> norm_num [s, t, p, block_dot, pairNormal, src, dst, q, vec3_dotProduct]
    · rintro (i | j) hi hj
      · fin_cases e <;> fin_cases i <;>
          norm_num [s, t, p, block_dot, pairNormal, src, dst, q, vec3_dotProduct] at *
      · fin_cases e <;> norm_num [s, p, block_dot, dot_unit, pairNormal, src, q, vec3_dotProduct]
  · refine ⟨block (normal i) (fun l => if l = j then normal i ⬝ᵥ q i else 0), ?_, ?_⟩
    · simp [s, t, p, block_dot, dot_unit]
    · rintro (l | l) hi hj
      · simpa [p, s, block_dot] using other i l (fun h => hi (by simp [s, h]))
      · have ne : l ≠ j := fun h => hj (by simp [t, h])
        simpa [p, s, block_dot, ne, dot_unit] using pos i
  · exact extra_pair i j

private theorem base_pairs : ∀ i j : Fin 5, i < j →
    (∃ e, src e = i ∧ dst e = j) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) := by decide

private theorem listed {i j : Fin 5} (lt : i < j)
    (h : Exposed (k := k) (.inl i) (.inl j)) :
    ∃ e : Edge k, s e = .inl i ∧ t e = .inl j := by
  obtain ⟨c, he, hm⟩ := h
  let f (i : Fin 5) := c ⬝ᵥ p (.inl i)
  have eq : f 0 + f 3 = f 1 + f 2 := by
    simp [f, p, q, block, dotProduct, Fin.sum_univ_succ]
    ring
  unfold f at eq
  rcases base_pairs i j lt with ⟨e, rfl, rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨.inl e, rfl, rfl⟩
  · linarith [hm (.inl 1) (by simp) (by simp), hm (.inl 2) (by simp) (by simp)]
  · linarith [hm (.inl 0) (by simp) (by simp), hm (.inl 3) (by simp) (by simp)]

theorem edge_iff {i j : Vertex k} (hne : i ≠ j) :
    Exposed i j ↔ (∃ e, s e = i ∧ t e = j) ∨ (∃ e, s e = j ∧ t e = i) := by
  constructor
  · intro h
    rcases i with (i | i) <;> rcases j with (j | j)
    · rcases lt_or_gt_of_ne (show i ≠ j from fun he => hne (by rw [he])) with lt | gt
      · exact Or.inl (listed lt h)
      · exact Or.inr (listed gt h.symm)
    · exact Or.inl ⟨.inr (.inl (i,j)), rfl, rfl⟩
    · exact Or.inr ⟨.inr (.inl (j,i)), rfl, rfl⟩
    · rcases lt_or_gt_of_ne (show i ≠ j from fun he => hne (by rw [he])) with lt | gt
      · exact Or.inl ⟨.inr (.inr ⟨(i,j), lt⟩), rfl, rfl⟩
      · exact Or.inr ⟨.inr (.inr ⟨(j,i), gt⟩), rfl, rfl⟩
  · rintro (⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩)
    · exact edges e
    · exact (edges e).symm

end StressFlex.Pyramid

module

public import StressFlex.Family
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-! # Geometry of the canonical prism and simplex family -/

@[expose] public section
noncomputable section
namespace StressFlex.Family
open Matrix Filter Topology

variable {k : ℕ}

/-! ## Interior points of the hull -/

private def tail4 (x : Vec (k + 3)) : Vec k := fun l => 4 * x l.succ.succ.succ

/-- Give the pole block one quarter of the total mass. -/
private def bary (x : Vec (k + 3)) : Vertex k → ℝ :=
  let l := 1/8 + (2 * x 0 - x 1)/6
  let m := 1/8 + (2 * x 1 - x 0)/6
  let n := 1/8 - (x 0 + x 1)/6
  let h := (x 2 - 1/8)/6
  Sum.elim ![l+h,m+h,n+h,l-h,m-h,n-h] (fun j => α (tail4 x) j / 4)

private theorem bary_pos {c : Vec (k + 3)} (hc : ∀ i, 0 < bary c i) :
    ∀ᶠ x in 𝓝 c, ∀ i, 0 < bary x i := by
  rw [eventually_all]
  intro i
  have hb : Continuous (fun x => bary x i) := by
    rcases i with (i | j)
    · fin_cases i <;> simp [bary] <;> fun_prop
    · cases j using Fin.cases <;> simp [bary, α, tail4] <;> fun_prop
  exact continuousAt_const.eventually_lt hb.continuousAt (hc i)

set_option maxHeartbeats 1000000 in
private theorem interior_of_bary {c : Vec (k + 3)} (hc : ∀ i, 0 < bary c i) :
    c ∈ interior (convexHull ℝ (Set.range (p (k := k)))) := by
  apply mem_interior_iff_mem_nhds.mpr
  refine (bary_pos hc).mono fun x hx => ?_
  have h₁ : ∑ i, bary x i = 1 := by
    rw [Fintype.sum_sum_type]
    simp only [bary, Sum.elim_inr, ← Finset.sum_div, sum_α]
    simp [Fin.sum_univ_succ]
    ring
  have hp : ∑ j : Pole k, bary x (.inr j) • p (.inr j) = block ![0,0,1/8]
      (fun l : Fin k => x l.succ.succ.succ) := by
    apply vec_ext <;> try intro l
    all_goals simp [Finset.sum_apply, p, bary, block, div_mul_eq_mul_div,
      ← Finset.sum_div, ← Finset.sum_mul, sum_α, moment, tail4]
    ring
  have h₂ : ∑ i, bary x i • p i = x := by
    rw [Fintype.sum_sum_type, hp]
    apply vec_ext <;> try intro l
    all_goals simp [bary, Fin.sum_univ_succ, p, prism, block]
    all_goals ring
  have hc := (convex_convexHull ℝ (Set.range p)).sum_mem (z := p)
    (fun i _ => (hx i).le) h₁ (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
  rwa [h₂] at hc

theorem apex_interior (k : ℕ) :
    (0 : Vec (k + 3)) ∈ interior (convexHull ℝ (Set.range (p (k := k)))) := by
  apply interior_of_bary
  rintro (i | j)
  · fin_cases i <;> norm_num [bary]
  · cases j using Fin.cases <;> simp [bary, α, tail4] <;> positivity

/-- The common point of the prism and the simplex: the barycentre of the poles,
hence their midpoint for `k = 1`. -/
def centre (k : ℕ) : Vec (k + 3) := block ![0,0,1/2] 0

theorem centre_eq (k : ℕ) : centre k = ∑ j : Pole k, (1 / ((k : ℝ) + 1)) • p (.inr j) := by
  have hs : ∑ j : Pole k, (1 / ((k : ℝ) + 1)) • p (.inr j) =
      ∑ j : Pole k, α (0 : Vec k) j • p (.inr j) := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    cases j using Fin.cases <;> simp [α]
  rw [hs]
  apply vec_ext <;> try intro l
  all_goals simp [centre, Finset.sum_apply, p, block, ← Finset.sum_mul, sum_α, moment]

theorem centre_interior (k : ℕ) :
    centre k ∈ interior (convexHull ℝ (Set.range (p (k := k)))) := by
  apply interior_of_bary
  rintro (i | j)
  · fin_cases i <;> norm_num [bary, centre, block]
  · cases j using Fin.cases <;> simp [bary, α, tail4, centre, block] <;> positivity

/-- No vertical bar carries weight when the cone point is the centre. -/
theorem centre_weights (k : ℕ) (e : Fin 9) :
    weights (1/2) (0 : Vec k) (.inl e) = 0 := by
  fin_cases e <;> norm_num [weights, prismWeight]

/-! ## Supporting functionals -/

def Exposed (i j : Vertex k) : Prop :=
  ∃ c : Vec (k + 3), c ⬝ᵥ p i = c ⬝ᵥ p j ∧
    ∀ l, l ≠ i → l ≠ j → c ⬝ᵥ p l < c ⬝ᵥ p i

private def prismNormal : Fin 6 → Vec 3 :=
  ![![2,-1,1], ![-1,2,1], ![-1,-1,1], ![2,-1,-1], ![-1,2,-1], ![-1,-1,-1]]

private def pairNormal : Fin 9 → Vec 3 :=
  ![![1,1,1], ![-2,1,1], ![1,-2,1], ![1,1,-1], ![-2,1,-1], ![1,-2,-1],
    ![2,-1,0], ![-1,2,0], ![-1,-1,0]]

private def poleNormal (j : Pole k) : Vec k :=
  fun l => (if j = l.succ then (k : ℝ) + 1 else 0) - 1

private theorem pole_dot (i j : Pole k) :
    poleNormal i ⬝ᵥ b j = if i = j then (k : ℝ) else -1 := by
  cases j using Fin.cases
  · have hz : ∀ i : Fin k, (0 : Pole k) ≠ i.succ := fun i => (Fin.succ_ne_zero i).symm
    cases i using Fin.cases <;> simp [dotProduct, poleNormal, b, Finset.sum_sub_distrib, hz]
  · simp [dotProduct, poleNormal, b, mul_ite, ite_sub]

private theorem max_prism (i : Fin 6) : prismNormal i ⬝ᵥ prism i = 3 := by
  fin_cases i <;> norm_num [prismNormal, prism, vec3_dotProduct]

set_option maxHeartbeats 1000000 in
private theorem other_prism (i j : Fin 6) (ne : j ≠ i) :
    prismNormal i ⬝ᵥ prism j < 3 := by
  fin_cases i <;> fin_cases j <;> norm_num [prismNormal, prism, vec3_dotProduct] at *

private theorem centre_lt (i : Fin 6) : prismNormal i ⬝ᵥ ![0,0,1/2] < 3 := by
  fin_cases i <;> norm_num [prismNormal, vec3_dotProduct]

theorem vertices (hk : 0 < k) (i : Vertex k) : Exposed i i := by
  rcases i with (i | i)
  · refine ⟨block (prismNormal i) 0, rfl, ?_⟩
    rintro (j | j) ne _
    · simpa [p, block_dot, max_prism] using other_prism i j (fun h => ne (by rw [h]))
    · simpa [p, block_dot, max_prism] using centre_lt i
  · refine ⟨block 0 (poleNormal i), rfl, ?_⟩
    rintro (j | j) ne _
    · simpa [p, block_dot, pole_dot] using hk
    · have h : i ≠ j := fun he => ne (by rw [he])
      simp [p, block_dot, pole_dot, h]
      linarith [show (0 : ℝ) < k from Nat.cast_pos.mpr hk]

set_option maxHeartbeats 1500000 in
private theorem prism_edges (k : ℕ) (e : Fin 9) :
    Exposed (k := k) (.inl (src e)) (.inl (dst e)) := by
  refine ⟨block (pairNormal e) 0, ?_, ?_⟩
  · fin_cases e <;> norm_num [p, block_dot, pairNormal, src, dst, prism, vec3_dotProduct]
  · rintro (i | j) hi hj
    · fin_cases e <;> fin_cases i <;>
        norm_num [p, block_dot, pairNormal, src, dst, prism, vec3_dotProduct] at *
    · fin_cases e <;> norm_num [p, block_dot, pairNormal, src, prism, vec3_dotProduct]

private theorem cross_edges (hk : 0 < k) (i : Fin 6) (j : Pole k) :
    Exposed (.inl i) (.inr j) := by
  let r := 3 - prismNormal i ⬝ᵥ ![0,0,1/2]
  refine ⟨block ((k : ℝ) • prismNormal i) (r • poleNormal j), ?_, ?_⟩
  · simp [p, block_dot, smul_dotProduct, max_prism, pole_dot, r]
    ring
  · rintro (l | l) hi hj
    · have ne : l ≠ i := fun h => hi (by rw [h])
      simpa [p, block_dot, smul_dotProduct, max_prism] using
        mul_lt_mul_of_pos_left (other_prism i l ne) (Nat.cast_pos.mpr hk)
    · have ne : j ≠ l := fun h => hj (by rw [h])
      simp only [p, Sum.elim_inr, Sum.elim_inl, block_dot, smul_dotProduct, max_prism,
        pole_dot, ite_eq_right ne, dotProduct_zero, add_zero, smul_eq_mul, r]
      nlinarith [centre_lt i, show (0 : ℝ) < k from Nat.cast_pos.mpr hk]

private theorem pole_edges (i j : Pole k) (hk : 2 ≤ k) (h : i < j) :
    Exposed (.inr i) (.inr j) := by
  refine ⟨block 0 (poleNormal i + poleNormal j), ?_, ?_⟩
  · simp [p, block_dot, add_dotProduct, pole_dot, h.ne, h.ne', add_comm]
  · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rintro (l | l) hi hj
    · simp [p, block_dot, add_dotProduct, pole_dot, h.ne']
      linarith
    · have ni : i ≠ l := fun he => hi (by rw [he])
      have nj : j ≠ l := fun he => hj (by rw [he])
      simp [p, block_dot, add_dotProduct, pole_dot, h.ne', ni, nj]
      linarith

theorem edges (hk : 0 < k) (e : Edge k) : Exposed (s e) (t e) := by
  rcases e with (e | ⟨i,j⟩ | ⟨⟨i,j⟩, h, h'⟩)
  · exact prism_edges k e
  · exact cross_edges hk i j
  · exact pole_edges i j h h'

theorem distinct (hk : 0 < k) : Function.Injective (p (k := k)) := by
  intro i j h
  by_contra ne
  obtain ⟨c, _, hm⟩ := vertices hk i
  exact (hm j (Ne.symm ne) (Ne.symm ne)).ne (by rw [h])

/-! ## No further exposed pairs -/

theorem Exposed.symm {i j : Vertex k} (h : Exposed i j) : Exposed j i := by
  obtain ⟨c, he, hm⟩ := h
  exact ⟨c, he.symm, fun l h₁ h₂ => (hm l h₂ h₁).trans_eq he⟩

private theorem prism_pairs : ∀ i j : Fin 6, i < j →
    (∃ e, src e = i ∧ dst e = j) ∨ (i = 0 ∧ j = 4) ∨ (i = 0 ∧ j = 5) ∨
    (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 3) ∨ (i = 2 ∧ j = 4) := by
  decide

private theorem no_diagonal {i j : Fin 6}
    (h : Exposed (k := k) (.inl i) (.inl j))
    (eq : prism i + prism j = prism (j - 3) + prism (i + 3))
    (hi : j - 3 ≠ i) (hj : j - 3 ≠ j) (li : i + 3 ≠ i) (lj : i + 3 ≠ j) : False := by
  obtain ⟨c, he, hm⟩ := h
  have hp : p (.inl i : Vertex k) + p (.inl j) = p (.inl (j - 3)) + p (.inl (i + 3)) := by
    apply vec_ext <;> try intro l
    · exact congrFun eq 0
    · exact congrFun eq 1
    · exact congrFun eq 2
    · simp [p, block]
  have hd := congrArg (fun x => c ⬝ᵥ x) hp
  simp only [dotProduct_add] at hd
  linarith [hm (.inl (j - 3)) (by simp [hi]) (by simp [hj]),
    hm (.inl (i + 3)) (by simp [li]) (by simp [lj])]

private theorem prism_listed {i j : Fin 6} (lt : i < j)
    (h : Exposed (k := k) (.inl i) (.inl j)) :
    ∃ e : Edge k, s e = .inl i ∧ t e = .inl j := by
  rcases prism_pairs i j lt with ⟨e, rfl, rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨.inl e, rfl, rfl⟩
  all_goals exfalso; apply no_diagonal h
  all_goals first | decide | (funext l; fin_cases l <;> norm_num [prism])

private theorem pole_segment : ¬Exposed (k := 1) (.inr 0) (.inr 1) := by
  rintro ⟨c, he, hm⟩
  have ha (i : Fin 6) := hm (.inl i) (by simp) (by simp)
  let f (i : Fin 6) := c ⬝ᵥ p (.inl i)
  have eq : c ⬝ᵥ p (.inr (0 : Pole 1)) + c ⬝ᵥ p (.inr (1 : Pole 1)) =
      (f 0 + f 1 + f 2)/2 + (f 3 + f 4 + f 5)/6 := by
    have hb₀ : b (0 : Pole 1) 0 = -1 := rfl
    have hb₁ : b (1 : Pole 1) 0 = 1 := rfl
    simp [f, p, prism, hb₀, hb₁, block, dotProduct, Fin.sum_univ_succ]
    ring
  unfold f at eq
  linarith [ha 0, ha 1, ha 2, ha 3, ha 4, ha 5]

private theorem poles_listed {i j : Pole k} (lt : i < j) (h : Exposed (.inr i) (.inr j)) :
    ∃ e : Edge k, s e = .inr i ∧ t e = .inr j := by
  by_cases hk : 2 ≤ k
  · exact ⟨.inr (.inr ⟨(i,j), hk, lt⟩), rfl, rfl⟩
  have hl : i.val < j.val := lt
  have hjk : j.val < k + 1 := j.isLt
  have : k = 1 := by omega
  subst k
  have hi : i = 0 := Fin.ext (show i.val = 0 by omega)
  have hj : j = 1 := Fin.ext (show j.val = 1 by omega)
  subst i; subst j
  exact (pole_segment h).elim

/-- Every exposed pair of distinct vertices occurs in the edge list, in one
of its two orders. The only omitted pairs are prism diagonals and, for k = 1,
the endpoints of the pole segment. -/
theorem edge_iff (hk : 0 < k) {i j : Vertex k} (hne : i ≠ j) :
    Exposed i j ↔ (∃ e, s e = i ∧ t e = j) ∨ (∃ e, s e = j ∧ t e = i) := by
  constructor
  · intro h
    rcases i with (i | i) <;> rcases j with (j | j)
    · rcases lt_or_gt_of_ne (show i ≠ j from fun he => hne (by rw [he])) with lt | gt
      · exact Or.inl (prism_listed lt h)
      · exact Or.inr (prism_listed gt h.symm)
    · exact Or.inl ⟨.inr (.inl (i,j)), rfl, rfl⟩
    · exact Or.inr ⟨.inr (.inl (j,i)), rfl, rfl⟩
    · rcases lt_or_gt_of_ne (show i ≠ j from fun he => hne (by rw [he])) with lt | gt
      · exact Or.inl (poles_listed lt h)
      · exact Or.inr (poles_listed gt h.symm)
  · rintro (⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩)
    · exact edges hk e
    · exact (edges hk e).symm

end StressFlex.Family

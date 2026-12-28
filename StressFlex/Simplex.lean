module

public import StressFlex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-! # The lower bound when the apex is unrestricted

All positions are relative to the apex. No exclusion of radial edges
or coincident apex and vertex is needed.
-/

namespace StressFlex
open Module

variable {d : ℕ} {V E : Type} [Fintype V]
  {s t : E → V} {p v : V → Vec d}

/-- Every prescribed function on the vertices is affine when no affine
hyperplane contains them and there are at most d + 1 of them. -/
private theorem affine_interpolation [Nonempty V]
    (full : ∀ c : Vec d, ∀ b : ℝ, (∀ i, c ⬝ᵥ p i = b) → c = 0)
    (small : Fintype.card V ≤ d + 1) (f : V → ℝ) :
    ∃ (c : Vec d) (b : ℝ), ∀ i, c ⬝ᵥ p i + b = f i := by
  let A : (Vec d × ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun x i => x.1 ⬝ᵥ p i + x.2
      map_add' := by
        intro x y
        funext i
        simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, Pi.add_apply]
        ring
      map_smul' := by
        intro r x
        funext i
        simp [smul_dotProduct, mul_add] }
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    rintro ⟨c,b⟩ h
    have he (i : V) : c ⬝ᵥ p i + b = 0 := congrFun h i
    have hc := full c (-b) (fun i => eq_neg_of_add_eq_zero_left (he i))
    exact Prod.ext hc (by simpa [hc] using he (Classical.arbitrary V))
  have hdim : finrank ℝ (Vec d × ℝ) = finrank ℝ (V → ℝ) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
    simpa [Vec, finrank_prod, finrank_pi_fintype] using small
  obtain ⟨⟨c,b⟩, h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi f
  exact ⟨c, b, congrFun h⟩

variable [DecidableEq V] [Fintype E] {w : E → ℝ} {a : V → ℝ}

/-- For a complete graph the mixed equations turn the pairing with each
vertex into the equilibrium equation at the apex. Linear span suffices. -/
public theorem complete_stress_flex
    (span : ∀ c : Vec d, (∀ i, c ⬝ᵥ p i = 0) → c = 0)
    (complete : ∀ i j, i ≠ j →
      (∃ e, s e = i ∧ t e = j) ∨ (∃ e, s e = j ∧ t e = i))
    (hv : Flex s t p v) (hw : Stress s t p w a) : defect a v = 0 := by
  have edge (e : E) : p (s e) ⬝ᵥ v (t e) = -(p (t e) ⬝ᵥ v (s e)) := by
    have h := hv.2 e
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hv.1, hv.1] at h
    linarith
  have mixed (i j : V) : p i ⬝ᵥ v j = -(p j ⬝ᵥ v i) := by
    by_cases h : i = j
    · simp [h, hv.1]
    rcases complete i j h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact edge e
    · rw [edge e, neg_neg]
  apply span
  intro j
  rw [dotProduct_comm, defect, dotProduct_sum]
  simp_rw [dotProduct_smul, mixed j, smul_neg, ← smul_dotProduct]
  rw [Finset.sum_neg_distrib, ← sum_dotProduct, hw.apex, zero_dotProduct, neg_zero]

/-- Any polytope counterexample requires at least d + 2 vertices. The
exposure condition is the one used in the explicit pyramid family. -/
public theorem simplex_stress_flex
    (full : ∀ c : Vec d, ∀ b : ℝ, (∀ i, c ⬝ᵥ p i = b) → c = 0)
    (small : Fintype.card V ≤ d + 1)
    (edges : ∀ i j, i ≠ j →
      (∃ c : Vec d, c ⬝ᵥ p i = c ⬝ᵥ p j ∧
        ∀ l, l ≠ i → l ≠ j → c ⬝ᵥ p l < c ⬝ᵥ p i) →
      (∃ e, s e = i ∧ t e = j) ∨ (∃ e, s e = j ∧ t e = i))
    (hv : Flex s t p v) (hw : Stress s t p w a) : defect a v = 0 := by
  refine complete_stress_flex (fun c => full c 0) ?_ hv hw
  intro i j h
  apply edges i j h
  let _ : Nonempty V := ⟨i⟩
  obtain ⟨c, b, hc⟩ := affine_interpolation full small (fun l => if l = i ∨ l = j then 1 else 0)
  refine ⟨c, ?_, ?_⟩
  · exact add_right_cancel (b := b) (by rw [hc, hc]; simp)
  · intro l hi hj
    exact lt_of_add_lt_add_right (a := b) (by rw [hc, hc]; simp [hi, hj])

end StressFlex

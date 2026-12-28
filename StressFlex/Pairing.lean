module

public import StressFlex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! The two edge quantities entering the stress-flex defect in three dimensions. -/
@[expose] public section

namespace StressFlex
open Matrix

variable {V E : Type} {s t : E → V} {p v : V → Vec 3}
  {w : E → ℝ} {a : V → ℝ}

section Local
variable {x y : Vec 3}

theorem angular (hx : x ≠ 0) (h : x ⬝ᵥ y = 0) : ∃ u, u ⨯₃ x = y := by
  refine ⟨(x ⬝ᵥ x)⁻¹ • (x ⨯₃ y), ?_⟩
  rw [map_smul, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul,
    dotProduct_comm y x, h, zero_smul, sub_zero, inv_smul_smul₀]
  exact mt dotProduct_self_eq_zero.mp hx

private theorem edge_plane (h : x ⨯₃ y ≠ 0) :
    ∃ q, x ⬝ᵥ q = 1 ∧ y ⬝ᵥ q = 1 := by
  have hn := mt dotProduct_self_eq_zero.mp h
  refine ⟨(x ⨯₃ y ⬝ᵥ x ⨯₃ y)⁻¹ • ((y - x) ⨯₃ (x ⨯₃ y)), ?_, ?_⟩
  · rw [dotProduct_smul, smul_eq_mul, ← triple_product_permutation (x ⨯₃ y) x (y - x),
      map_sub, cross_self, sub_zero, inv_mul_cancel₀ hn]
  · rw [dotProduct_smul, smul_eq_mul, ← triple_product_permutation (x ⨯₃ y) y (y - x),
      map_sub, cross_self, zero_sub, cross_anticomm, inv_mul_cancel₀ hn]

private theorem edge_identity (u q : Vec 3) (hu : x ⨯₃ y ⬝ᵥ u = 0)
    (hx : x ⬝ᵥ q = 1) (hy : y ⬝ᵥ q = 1) :
    u ⨯₃ (y - x) = (u ⬝ᵥ q) • (x ⨯₃ y) := by
  have h : x ⨯₃ y ⨯₃ q = y - x := by
    rw [cross_cross_eq_smul_sub_smul, hx, hy, one_smul, one_smul]
  rw [← h, cross_cross_eq_smul_sub_smul', hu, zero_smul, sub_zero]

/-- On any plane of height one through an edge, the same scalar is obtained. -/
theorem edge_factor (h : x ⨯₃ y ≠ 0) (u z : Vec 3)
    (hv : (y - x) ⬝ᵥ (z ⨯₃ y - u ⨯₃ x) = 0) :
    ∃ b : ℝ, (u - z) ⨯₃ (y - x) = b • (x ⨯₃ y) ∧
      ∀ q, x ⬝ᵥ q = 1 → y ⬝ᵥ q = 1 → b = (u - z) ⬝ᵥ q := by
  have hu : x ⨯₃ y ⬝ᵥ (u - z) = 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dot_cross_self, dot_cross_self,
      triple_product_permutation y u x, triple_product_permutation x z y,
      ← cross_anticomm x y, dotProduct_neg] at hv
    rw [dotProduct_comm, sub_dotProduct]
    linear_combination -hv
  obtain ⟨q, hx, hy⟩ := edge_plane h
  refine ⟨_, edge_identity _ q hu hx hy, fun r hr hs => ?_⟩
  exact smul_left_injective ℝ h ((edge_identity _ q hu hx hy).symm.trans
    (edge_identity _ r hu hr hs))

end Local

section Global
variable [Fintype V] [Fintype E] [DecidableEq V]

/-- Summation by parts uses only equilibrium. -/
theorem work (hw : Stress s t p w a) (y : V → Vec 3) :
    defect a (fun i => y i ⨯₃ p i) =
      ∑ e, w e • ((y (s e) - y (t e)) ⨯₃ (p (t e) - p (s e))) := by
  unfold defect
  unfold Stress at hw
  simp_rw [← map_smul, ← hw, map_sum, map_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [sub_smul, Finset.sum_sub_distrib, ite_smul, map_sub, LinearMap.sub_apply, smul_sub]

/-- One coordinate of the vector-valued circulation. -/
def flux (s t : E → V) (p : V → Vec 3) (w : E → ℝ) (k : Fin 3) (e : E) : ℝ :=
  w e * (p (s e) ⨯₃ p (t e)) k

theorem flux_cycle (hw : Stress s t p w a) (k : Fin 3) : Cycle s t (flux s t p w k) := by
  intro u
  have h := congrFun (work hw fun i => u i • p i) k
  simp only [map_smul, LinearMap.smul_apply, cross_self, smul_zero, defect, Finset.sum_const_zero,
    Pi.zero_apply, map_sub, LinearMap.sub_apply, zero_sub, Pi.neg_apply, sub_zero,
    Pi.sub_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [← neg_zero, h, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold flux
  rw [← cross_anticomm (p (s e)) (p (t e)), Pi.neg_apply]
  ring

end Global
end StressFlex

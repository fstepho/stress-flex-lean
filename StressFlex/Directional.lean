module

public import StressFlex.Rank
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Moving the cone point along a line -/

namespace StressFlex

variable {V E : Type} {d : ℕ}

variable [Fintype V] [Fintype E] {s t : E → V} {p v : V → Vec d}
  {w : E → ℝ} {a : V → ℝ}

/-- Pair the rigidity map with arbitrary weights on the edges and spokes. -/
private noncomputable def form (s t : E → V) (p : V → Vec d) :
    (V → Vec d) →ₗ[ℝ] (E ⊕ V → ℝ) →ₗ[ℝ] ℝ :=
  (dotProductBilin ℝ ℝ).comp (rigidity s t p)

private theorem constant_form (s t : E → V) (y : Vec d) (v : V → Vec d)
    (w : E → ℝ) (a : V → ℝ) :
    form s t (fun _ => y) v (Sum.elim w a) = y ⬝ᵥ defect a v := by
  change rigidity s t (fun _ => y) v ⬝ᵥ Sum.elim w a = _
  rw [dotProduct_comm, dotProduct, Fintype.sum_sum_type]
  simp [rigidity, defect, dotProduct_sum, dotProduct_smul]

private theorem flex_iff : form s t p v = 0 ↔ Flex s t p v := by
  rw [LinearMap.ext_iff]
  change (∀ z, rigidity s t p v ⬝ᵥ z = 0) ↔ _
  rw [dotProduct_eq_zero_iff, funext_iff, Sum.forall, and_comm]
  rfl

variable [DecidableEq V]

private noncomputable def force (s t : E → V) (p : V → Vec d) (w : E → ℝ) (i : V) :=
  ∑ e, ((if s e = i then w e else 0) - (if t e = i then w e else 0)) •
    (p (t e) - p (s e))

private theorem balance (v : V → Vec d) :
    form s t p v (Sum.elim w a) = ∑ i, (a i • p i - force s t p w i) ⬝ᵥ v i := by
  change rigidity s t p v ⬝ᵥ Sum.elim w a = _
  rw [dotProduct_comm, dotProduct, Fintype.sum_sum_type]
  have h (i : V) : (a i • p i - force s t p w i) ⬝ᵥ v i =
      a i * (p i ⬝ᵥ v i) - force s t p w i ⬝ᵥ v i := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, sub_eq_neg_add]
  refine congrArg (· + ∑ i, a i * (p i ⬝ᵥ v i)) ?_
  simp_rw [force, sum_dotProduct]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [rigidity, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, smul_dotProduct,
    smul_eq_mul, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [dotProduct_sub, mul_sub, neg_sub]

private theorem linearized_balance (b : V → ℝ) (y : Vec d) :
    (form s t p).flip (Sum.elim w a) = (form s t (fun _ => y)).flip (Sum.elim 0 b) ↔
      ∀ i, force s t p w i = a i • p i - b i • y := by
  rw [LinearMap.ext_iff]
  simp_rw [LinearMap.flip_apply, balance (s := s) (t := t) (p := p), constant_form, defect,
    dotProduct_sum, dotProduct_smul, ← smul_dotProduct]
  constructor
  · intro h i
    have hi : a i • p i - force s t p w i = b i • y := by
      apply dotProduct_eq
      intro x
      simpa [Pi.single_apply, apply_ite (dotProduct _)] using h (Pi.single i x)
    rw [← hi, sub_sub_cancel]
  · intro h v
    simp_rw [h, sub_sub_cancel]

/-- Exact, finite displacement. A flex at the original apex and a stress
at the other apex have defect perpendicular to the displacement. -/
public theorem displaced_balance (hv : Flex s t p v) {z : Vec d}
    (hw : Stress s t (fun i => p i - z) w a) : z ⬝ᵥ defect a v = 0 := by
  have h := (linearized_balance (s := s) (t := t) (p := p) (w := w) (a := a) a z).mpr
    (fun i => by simpa [force, smul_sub, sub_sub_sub_cancel_right] using hw i)
  have he := DFunLike.congr_fun h v
  rw [LinearMap.flip_apply, LinearMap.flip_apply, constant_form, flex_iff.mpr hv] at he
  exact he.symm

/-- Only the spoke weights need to be approximable, on every line
through the apex. No differentiability or rank hypothesis is used. -/
public theorem stress_flex_of_spoke_limits (hv : Flex s t p v)
    (ha : ∀ y : Vec d, a ∈ closure {b : V → ℝ | ∃ r : ℝ, r ≠ 0 ∧
      ∃ weights, Stress s t (fun i => p i - r • y) weights b}) :
    defect a v = 0 := by
  apply dotProduct_eq_zero_iff.mp
  intro y
  rw [dotProduct_comm]
  have closed : IsClosed {b : V → ℝ | y ⬝ᵥ defect b v = 0} := by
    apply isClosed_eq _ continuous_const
    simp only [defect, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    fun_prop
  refine closure_minimal ?_ closed (ha y)
  rintro b ⟨r, hr, weights, hw⟩
  have h := displaced_balance hv (z := r • y) hw
  rw [smul_dotProduct, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hr

/-- The same identity with the roles exchanged: the stress belongs to the
original apex and the flex to the displaced one. -/
public theorem displaced_flex {z : Vec d} (hv : Flex s t (fun i => p i - z) v)
    (hw : Stress s t p w a) : z ⬝ᵥ defect a v = 0 := by
  have h := displaced_balance (z := -z) hv (w := w) (a := a)
    (by simpa only [sub_neg_eq_add, sub_add_cancel] using hw)
  simpa only [neg_dotProduct, neg_eq_zero] using h

/-- Theorem 1.3 of the manuscript. On every line through the apex, either the
spoke weights or the velocities are limits of admissible ones. -/
public theorem stress_flex_of_limits (hv : Flex s t p v) (hw : Stress s t p w a)
    (hl : ∀ y : Vec d,
      a ∈ closure {b : V → ℝ | ∃ r : ℝ, r ≠ 0 ∧
        ∃ weights, Stress s t (fun i => p i - r • y) weights b} ∨
      v ∈ closure {u : V → Vec d | ∃ r : ℝ, r ≠ 0 ∧
        Flex s t (fun i => p i - r • y) u}) :
    defect a v = 0 := by
  apply dotProduct_eq_zero_iff.mp
  intro y
  rw [dotProduct_comm]
  rcases hl y with ha | hu
  · have closed : IsClosed {b : V → ℝ | y ⬝ᵥ defect b v = 0} := by
      apply isClosed_eq _ continuous_const
      simp only [defect, dotProduct_sum, dotProduct_smul, smul_eq_mul]
      fun_prop
    refine closure_minimal ?_ closed ha
    rintro b ⟨r, hr, weights, hb⟩
    have h := displaced_balance hv (z := r • y) hb
    rw [smul_dotProduct, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hr
  · have closed : IsClosed {u : V → Vec d | y ⬝ᵥ defect a u = 0} := by
      apply isClosed_eq _ continuous_const
      simp only [defect, dotProduct]
      fun_prop
    refine closure_minimal ?_ closed hu
    rintro u ⟨r, hr, hu⟩
    have h := displaced_flex (z := r • y) hu hw
    rw [smul_dotProduct, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hr

end StressFlex

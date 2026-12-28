module

public import StressFlex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! # Moving the apex in any dimension

Maximal rank as the apex varies suffices for stress-flex orthogonality.
There is no genericity assumption on the base framework.
-/

namespace StressFlex
open Module Filter Topology

/-- A fixed vector in the images away from zero stays in the image at zero
provided the rank does not drop there. Otherwise, adjoining this vector
to a basis of the image gives too many independent vectors near zero. -/
private theorem mem_range_at_zero {U Y : Type} [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : ℝ → U →ₗ[ℝ] Y) (cont : ∀ x, Continuous (fun t => A t x))
    (hmax : ∀ t, finrank ℝ (LinearMap.range (A t)) ≤ finrank ℝ (LinearMap.range (A 0)))
    (y : Y) (hy : ∀ t, t ≠ 0 → y ∈ LinearMap.range (A t)) : y ∈ LinearMap.range (A 0) := by
  classical
  by_contra hn
  let R := LinearMap.range (A 0)
  let B := finBasis ℝ R
  choose x hx using fun i => (B i).property
  let z (t : ℝ) : Option (Fin (finrank ℝ R)) → Y := fun i =>
    Option.casesOn' i y (fun j => A t (x j))
  have hz : LinearIndependent ℝ (z 0) := by
    apply linearIndependent_option'.mpr
    constructor
    · simp_rw [hx]
      exact B.linearIndependent.map' R.subtype (LinearMap.ker_eq_bot.mpr R.subtype_injective)
    · intro h
      apply hn
      apply Submodule.span_le.mpr _ h
      rintro _ ⟨i, rfl⟩
      exact ⟨x i, rfl⟩
  have hc : Continuous z := by
    apply continuous_pi
    rintro (_ | i)
    · exact continuous_const
    · exact cont (x i)
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), LinearIndependent ℝ (z t) :=
    ((hc.tendsto 0).eventually hz.eventually).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hlt, ht⟩ := (he.and (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  have hsub : Submodule.span ℝ (Set.range (z t)) ≤ LinearMap.range (A t) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨(_ | i), rfl⟩
    · exact hy t ht
    · exact ⟨x i, rfl⟩
  have h := (Submodule.finrank_mono hsub).trans (hmax t)
  rw [finrank_span_eq_card hlt, Fintype.card_option, Fintype.card_fin] at h
  exact Nat.not_succ_le_self _ h

@[expose] public section
noncomputable section
variable {V E : Type} {d : ℕ}

/-- Rates of change of half the squared lengths, first on the base edges
and then on all spokes. The apex is fixed at the origin. -/
def rigidity (s t : E → V) (p : V → Vec d) : (V → Vec d) →ₗ[ℝ] (E ⊕ V → ℝ) where
  toFun x := Sum.elim (fun e => (p (t e) - p (s e)) ⬝ᵥ (x (t e) - x (s e)))
    (fun i => p i ⬝ᵥ x i)
  map_add' x y := by
    funext j
    cases j <;> simp [add_sub_add_comm, dotProduct_add]
  map_smul' k x := by
    funext j
    cases j <;> simp [← smul_sub, dotProduct_smul]

variable [Fintype V] [Fintype E] [DecidableEq V]
  {s t : E → V} {p v : V → Vec d} {w : E → ℝ} {a : V → ℝ}

/-- The maximum is over all apex positions, with every base vertex kept fixed. -/
theorem stress_flex_of_max_rank
    (hmax : ∀ c : Vec d, finrank ℝ (LinearMap.range (rigidity s t (fun i => p i - c))) ≤
      finrank ℝ (LinearMap.range (rigidity s t p)))
    (hv : Flex s t p v) (hw : Stress s t p w a) : defect a v = 0 := by
  apply dotProduct_self_eq_zero.mp
  let u := defect a v
  let A (k : ℝ) := rigidity s t (fun i => p i - k • (-u))
  let y : E ⊕ V → ℝ := Sum.elim 0 (fun i => u ⬝ᵥ v i)
  have h₀ : A 0 = rigidity s t p := by simp [A]
  have cont (x : V → Vec d) : Continuous (fun k => A k x) := by
    apply continuous_pi
    rintro (e | i)
    · simp [A, rigidity]
      exact continuous_const
    · simp only [A, rigidity, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr,
        sub_dotProduct, smul_dotProduct, smul_eq_mul]
      fun_prop
  have hy (k : ℝ) (hk : k ≠ 0) : y ∈ LinearMap.range (A k) := by
    refine ⟨k⁻¹ • v, ?_⟩
    rw [map_smul]
    have h : A k v = k • y := by
      funext j
      cases j with
      | inl e =>
        change ((p (t e) - k • (-u)) - (p (s e) - k • (-u))) ⬝ᵥ
          (v (t e) - v (s e)) = k • (0 : ℝ)
        rw [sub_sub_sub_cancel_right, hv.2, smul_zero]
      | inr i => simp [A, y, rigidity, hv.1, smul_dotProduct]
    rw [h, inv_smul_smul₀ hk]
  have hm := mem_range_at_zero A cont (fun k => by rw [h₀]; exact hmax _) y hy
  rw [h₀] at hm
  obtain ⟨x, hx⟩ := hm
  have hb (e : E) : (p (t e) - p (s e)) ⬝ᵥ (x (t e) - x (s e)) = 0 :=
    congrFun hx (.inl e)
  have hs (i : V) : p i ⬝ᵥ x i = u ⬝ᵥ v i := congrFun hx (.inr i)
  change u ⬝ᵥ (∑ i, a i • v i) = 0
  unfold Stress at hw
  rw [dotProduct_sum]
  simp_rw [dotProduct_smul, ← hs, ← smul_dotProduct, ← hw, sum_dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  simp only [smul_dotProduct, smul_eq_mul, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← mul_sub, ← dotProduct_sub, ← neg_sub (x (t e)), dotProduct_neg, hb]
  simp

end
end
end StressFlex

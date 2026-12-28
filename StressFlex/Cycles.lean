module

public import StressFlex.Pairing
public import StressFlex.Euler

/-! The three-dimensional identity. The surface only enters through real cycles. -/
@[expose] public section
noncomputable section

namespace StressFlex
open Matrix
variable {V E F : Type} [Fintype E] {s t : E → V} {p v : V → Vec 3}

/-- Real cycles supported on edges in an affine plane missing the origin. -/
def PlaneCycles (s t : E → V) (p : V → Vec 3) : Set (E → ℝ) :=
  {c | Cycle s t c ∧ ∃ q, ∀ e, c e ≠ 0 →
    p (s e) ⬝ᵥ q = 1 ∧ p (t e) ⬝ᵥ q = 1}

private theorem vanishes {α : E → ℝ} {y : V → Vec 3}
    (hα : ∀ e q, p (s e) ⬝ᵥ q = 1 → p (t e) ⬝ᵥ q = 1 →
      α e = (y (s e) - y (t e)) ⬝ᵥ q)
    {c : E → ℝ} (hc : c ∈ Submodule.span ℝ (PlaneCycles s t p)) :
    c ⬝ᵥ α = 0 := by
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨cyc, q, hq⟩ := hc
    have hz := cyc fun i => -(y i ⬝ᵥ q)
    refine Eq.trans ?_ hz
    rw [dotProduct]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : c e = 0
    · simp [he]
    rw [hα e q (hq e he).1 (hq e he).2, sub_dotProduct, neg_sub_neg]
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, zero_add]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

variable [Fintype V] [DecidableEq V]

/-- A single cochain, independent of the stress, computes all defects.
It vanishes on the span of the plane cycles. -/
theorem period_pairing (hp : ∀ i, p i ≠ 0)
    (he : ∀ e, p (s e) ⨯₃ p (t e) ≠ 0) (hv : Flex s t p v) :
    ∃ (y : V → Vec 3) (α : E → ℝ),
      (∀ i, y i ⨯₃ p i = v i) ∧
      (∀ e, (y (s e) - y (t e)) ⨯₃ (p (t e) - p (s e)) =
        α e • (p (s e) ⨯₃ p (t e))) ∧
      (∀ c ∈ Submodule.span ℝ (PlaneCycles s t p), c ⬝ᵥ α = 0) ∧
      ∀ w a, Stress s t p w a → ∀ k, defect a v k = flux s t p w k ⬝ᵥ α := by
  choose y hy using fun i => angular (hp i) (hv.1 i)
  have bar (e : E) := hv.2 e
  simp_rw [← hy] at bar
  choose α hα using fun e => edge_factor (he e) _ _ (bar e)
  refine ⟨y, α, hy, fun e => (hα e).1, fun _ hc => vanishes (y := y)
    (fun e => (hα e).2) hc, ?_⟩
  intro w a hw k
  have eq : v = fun i => y i ⨯₃ p i := (funext hy).symm
  rw [eq, work hw, Finset.sum_apply]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro e _
  rw [(hα e).1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  unfold flux
  ring

/-- It suffices that the three circulations of the chosen stress are generated
by plane cycles. No topology or decomposition of other stresses is needed. -/
theorem stress_flex_of_flux (hp : ∀ i, p i ≠ 0)
    (he : ∀ e, p (s e) ⨯₃ p (t e) ≠ 0)
    {w : E → ℝ} {a : V → ℝ}
    (gen : ∀ k, flux s t p w k ∈ Submodule.span ℝ (PlaneCycles s t p))
    (hv : Flex s t p v) (hw : Stress s t p w a) : defect a v = 0 := by
  obtain ⟨_, α, _, _, hα, h⟩ := period_pairing hp he hv
  exact funext fun k => (h w a hw k).trans (hα _ (gen k))

theorem stress_flex (hp : ∀ i, p i ≠ 0)
    (he : ∀ e, p (s e) ⨯₃ p (t e) ≠ 0)
    (gen : ∀ c, Cycle s t c → c ∈ Submodule.span ℝ (PlaneCycles s t p))
    {w : E → ℝ} {a : V → ℝ}
    (hv : Flex s t p v) (hw : Stress s t p w a) : defect a v = 0 :=
  stress_flex_of_flux hp he (fun k => gen _ (flux_cycle hw k)) hv hw

section Sphere

variable [Fintype F] [Nonempty V] [Nonempty F]

omit [DecidableEq V] in
/-- Every cycle is in the span of S once S contains the cycles supported on each face but one. -/
theorem sphere_span (S : Set (E → ℝ)) (l r : E → F)
    (euler : Fintype.card V + Fintype.card F = Fintype.card E + 2)
    (primal : ∀ u : V → ℝ, (∀ e, u (s e) = u (t e)) → ∀ i j, u i = u j)
    (dual : ∀ b : F → ℝ, (∀ e, b (l e) = b (r e)) → ∀ i j, b i = b j)
    (boundary : ∀ b : F → ℝ, Cycle s t (fun e => b (l e) - b (r e)))
    (omitFace : F)
    (mem : ∀ f, f ≠ omitFace → ∀ u, Cycle s t u →
      (∀ e, u e ≠ 0 → l e = f ∨ r e = f) → u ∈ S)
    (c : E → ℝ) (hc : Cycle s t c) :
    c ∈ Submodule.span ℝ S := by
  classical
  obtain ⟨b, hb⟩ := cycle_decomposition s t l r euler primal dual boundary c hc
  let d (f g : F) := if g = f then b f - b omitFace else 0
  have heq : c = ∑ f, (fun e => d f (l e) - d f (r e)) := by
    funext e
    simp [Finset.sum_apply, Finset.sum_sub_distrib, d, hb]
  rw [heq]
  apply Submodule.sum_mem
  intro f _
  by_cases h : f = omitFace
  · simp [d, h]
    exact Submodule.zero_mem _
  apply Submodule.subset_span
  refine mem f h _ (boundary (d f)) ?_
  intro e he
  by_contra! hne
  exact he (by simp [d, hne.1, hne.2])

omit [DecidableEq V] in
/-- Good facial cycles generate if at most one face is exceptional. -/
theorem sphere_generation (l r : E → F)
    (euler : Fintype.card V + Fintype.card F = Fintype.card E + 2)
    (primal : ∀ u : V → ℝ, (∀ e, u (s e) = u (t e)) → ∀ i j, u i = u j)
    (dual : ∀ b : F → ℝ, (∀ e, b (l e) = b (r e)) → ∀ i j, b i = b j)
    (boundary : ∀ b : F → ℝ, Cycle s t (fun e => b (l e) - b (r e)))
    (omitFace : F)
    (planes : ∀ f, f ≠ omitFace → ∃ q, ∀ e, l e = f ∨ r e = f →
      p (s e) ⬝ᵥ q = 1 ∧ p (t e) ⬝ᵥ q = 1)
    (c : E → ℝ) (hc : Cycle s t c) :
    c ∈ Submodule.span ℝ (PlaneCycles s t p) := by
  apply sphere_span _ l r euler primal dual boundary omitFace _ c hc
  intro f h u hu hsu
  obtain ⟨q, hq⟩ := planes f h
  exact ⟨hu, q, fun e he => hq e (hsu e he)⟩

/-- Oriented sphere data. The apex may be in the plane of one face,
and even that face need not be planar. -/
theorem sphere_stress_flex (l r : E → F)
    (euler : Fintype.card V + Fintype.card F = Fintype.card E + 2)
    (primal : ∀ u : V → ℝ, (∀ e, u (s e) = u (t e)) → ∀ i j, u i = u j)
    (dual : ∀ b : F → ℝ, (∀ e, b (l e) = b (r e)) → ∀ i j, b i = b j)
    (boundary : ∀ b : F → ℝ, Cycle s t (fun e => b (l e) - b (r e)))
    (twoFaces : ∀ e, l e ≠ r e) (omitFace : F)
    (planes : ∀ f, f ≠ omitFace → ∃ q, ∀ e, l e = f ∨ r e = f →
      p (s e) ⬝ᵥ q = 1 ∧ p (t e) ⬝ᵥ q = 1)
    (hp : ∀ i, p i ≠ 0) (distinct : ∀ e, p (s e) ≠ p (t e))
    {w : E → ℝ} {a : V → ℝ}
    (hv : Flex s t p v) (hw : Stress s t p w a) : defect a v = 0 := by
  apply stress_flex hp _ (sphere_generation l r euler primal dual boundary omitFace planes) hv hw
  intro e h
  obtain ⟨f, hf, he⟩ : ∃ f, f ≠ omitFace ∧ (l e = f ∨ r e = f) := by
    by_cases hle : l e = omitFace
    · exact ⟨r e, fun hre => twoFaces e (hle.trans hre.symm), Or.inr rfl⟩
    exact ⟨l e, hle, Or.inl rfl⟩
  obtain ⟨q, hq⟩ := planes f hf
  obtain ⟨hs, ht⟩ := hq e he
  have hd := cross_cross_eq_smul_sub_smul (p (s e)) (p (t e)) q
  rw [h, map_zero, LinearMap.zero_apply, hs, ht, one_smul, one_smul] at hd
  exact distinct e (sub_eq_zero.mp hd.symm).symm

end Sphere
end StressFlex

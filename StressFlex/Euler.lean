module

public import StressFlex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Euler's formula implies that face boundaries span the real cycle space. -/

namespace StressFlex

variable {V E F : Type} [Fintype E]

/-- In a sum of a gradient and a cycle, the gradient vanishes if the sum is a cycle. -/
private theorem gradient_zero {s t : E → V} {c d : E → ℝ} (hc : Cycle s t c)
    (hd : Cycle s t d) (u : V → ℝ) (h : ∀ e, u (t e) - u (s e) + d e = c e) :
    ∀ e, u (s e) = u (t e) := by
  have hg : (fun e => u (t e) - u (s e)) = (0 : E → ℝ) := by
    apply dotProduct_self_eq_zero.mp
    unfold dotProduct
    have diff := congrArg₂ (· - ·) (hc u) (hd u)
    rw [sub_self, ← Finset.sum_sub_distrib] at diff
    refine Eq.trans ?_ diff
    apply Finset.sum_congr rfl
    intro e _
    rw [← h e, add_mul, add_sub_cancel_right]
  exact fun e => (sub_eq_zero.mp (congrFun hg e)).symm

/-- The two connected graphs encode vertices and faces. A function on the faces
gives a linear combination of boundaries by taking its left minus right value.
If these boundaries are cycles and the Euler characteristic is two, every
cycle is such a combination. -/
public theorem cycle_decomposition [Fintype V] [Fintype F] [Nonempty V] [Nonempty F]
    (s t : E → V) (l r : E → F)
    (euler : Fintype.card V + Fintype.card F = Fintype.card E + 2)
    (primal : ∀ u : V → ℝ, (∀ e, u (s e) = u (t e)) → ∀ i j, u i = u j)
    (dual : ∀ b : F → ℝ, (∀ e, b (l e) = b (r e)) → ∀ i j, b i = b j)
    (boundary : ∀ b : F → ℝ, Cycle s t (fun e => b (l e) - b (r e)))
    (c : E → ℝ) (hc : Cycle s t c) :
    ∃ b : F → ℝ, ∀ e, c e = b (l e) - b (r e) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty V›
  obtain ⟨f₀⟩ := ‹Nonempty F›
  -- Record one value of each potential to recover its additive constant.
  let A : ((V → ℝ) × (F → ℝ)) →ₗ[ℝ] ((E → ℝ) × ℝ × ℝ) :=
    { toFun := fun (u, b) =>
        (fun e => u (t e) - u (s e) + (b (l e) - b (r e)), u i₀, b f₀)
      map_add' := by
        intro x y
        refine Prod.ext (funext fun e => ?_) rfl
        simp only [Prod.fst_add, Pi.add_apply]
        ring
      map_smul' := by
        intro k x
        refine Prod.ext (funext fun e => ?_) rfl
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring }
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    rintro ⟨u, b⟩ h
    have h₀ : Cycle s t 0 := by intro x; simp
    have he : ∀ e, u (t e) - u (s e) + (b (l e) - b (r e)) = 0 :=
      congrFun (congrArg Prod.fst h)
    have hu := gradient_zero h₀ (boundary b) u he
    have hb : ∀ e, b (l e) = b (r e) := by
      intro e
      simpa [hu e, sub_eq_zero] using he e
    exact Prod.ext (funext fun i => (primal u hu i i₀).trans (congrArg Prod.fst
      (congrArg Prod.snd h))) (funext fun f => (dual b hb f f₀).trans
      (congrArg Prod.snd (congrArg Prod.snd h)))
  have hsurj : Function.Surjective A := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hinj
    simpa [Module.finrank_prod, Module.finrank_pi_fintype] using euler
  obtain ⟨⟨u, b⟩, h⟩ := hsurj (c, 0, 0)
  have he : ∀ e, u (t e) - u (s e) + (b (l e) - b (r e)) = c e :=
    congrFun (congrArg Prod.fst h)
  have hu := gradient_zero hc (boundary b) u he
  exact ⟨b, fun e => by simpa [hu e] using (he e).symm⟩

end StressFlex

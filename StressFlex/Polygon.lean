module

public import StressFlex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! For a connected graph in the plane with nonzero positions and no radial edge,
every stress is orthogonal to every flex. -/
@[expose] public section
noncomputable section

namespace StressFlex

private theorem angular₂ {p v : Vec 2} (hp : p ≠ 0) (h : p ⬝ᵥ v = 0) :
    ∃ r : ℝ, v 0 = -r * p 1 ∧ v 1 = r * p 0 := by
  simp only [dotProduct, Fin.sum_univ_two] at h
  by_cases h₀ : p 0 = 0
  · have h₁ : p 1 ≠ 0 := by
      intro hz
      apply hp
      funext i
      fin_cases i
      · exact h₀
      · exact hz
    simp [h₀, h₁] at h
    exact ⟨-(v 0 / p 1), by rw [neg_neg, div_mul_cancel₀ _ h₁], by simp [h, h₀]⟩
  refine ⟨v 1 / p 0, ?_, (div_mul_cancel₀ _ h₀).symm⟩
  field_simp
  linear_combination h

theorem planar_stress_flex {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [Nonempty V]
    {s t : E → V} {p v : V → Vec 2} {w : E → ℝ} {a : V → ℝ}
    (hp : ∀ i, p i ≠ 0)
    (he : ∀ e, p (s e) 0 * p (t e) 1 - p (s e) 1 * p (t e) 0 ≠ 0)
    (conn : ∀ u : V → ℝ, (∀ e, u (s e) = u (t e)) → ∀ i j, u i = u j)
    (hv : Flex s t p v) (hw : Stress s t p w a) : defect a v = 0 := by
  choose r h₀ h₁ using fun i => angular₂ (hp i) (hv.1 i)
  have hc : ∀ i j, r i = r j := by
    apply conn
    intro e
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_right (he e)
    have h := hv.2 e
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, h₀, h₁] at h
    linear_combination -h
  let j := Classical.arbitrary V
  have ha (k : Fin 2) := congrFun hw.apex k
  funext k
  simp only [defect, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha ⊢
  fin_cases k
  · rw [show (0 : ℝ) = -r j * ∑ i, a i * p i 1 by rw [ha, mul_zero], Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change a i * v i 0 = _
    rw [h₀, hc i j]
    ring
  · rw [show (0 : ℝ) = r j * ∑ i, a i * p i 0 by rw [ha, mul_zero], Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change a i * v i 1 = _
    rw [h₁, hc i j]
    ring

end StressFlex

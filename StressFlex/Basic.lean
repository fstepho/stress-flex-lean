module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! A bar on each edge and a bar from every vertex to a fixed apex at zero.
Edges are listed once with arbitrary orientation. All weights are signed. -/
@[expose] public section

namespace StressFlex

abbrev Vec (d : ℕ) := Fin d → ℝ

variable {V E : Type} {d : ℕ}

def Flex (s t : E → V) (p v : V → Vec d) : Prop :=
  (∀ i, p i ⬝ᵥ v i = 0) ∧
  ∀ e, (p (t e) - p (s e)) ⬝ᵥ (v (t e) - v (s e)) = 0

def Stress [Fintype E] [DecidableEq V] (s t : E → V) (p : V → Vec d)
    (w : E → ℝ) (a : V → ℝ) : Prop :=
  ∀ i, (∑ e, ((if s e = i then w e else 0) - (if t e = i then w e else 0)) •
    (p (t e) - p (s e))) = a i • p i

def defect [Fintype V] (a : V → ℝ) (v : V → Vec d) : Vec d :=
  ∑ i, a i • v i

/-- A real circulation, tested against arbitrary vertex potentials. -/
def Cycle [Fintype E] (s t : E → V) (c : E → ℝ) : Prop :=
  ∀ u : V → ℝ, (∑ e, c e * (u (t e) - u (s e))) = 0

/-- The equilibrium equation at the apex follows from the vertex equations. -/
theorem Stress.apex [Fintype V] [Fintype E] [DecidableEq V]
    {s t : E → V} {p : V → Vec d} {w : E → ℝ} {a : V → ℝ}
    (hw : Stress s t p w a) : ∑ i, a i • p i = 0 := by
  unfold Stress at hw
  simp_rw [← hw]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  simp [sub_smul, Finset.sum_sub_distrib, ite_smul]

end StressFlex

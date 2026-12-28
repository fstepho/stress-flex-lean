module

public import StressFlex.Basic

/-! # The nine-vertex torus

The bar equations and the defect are checked here. The paper proves the embedding.
-/

@[expose] public section
noncomputable section

namespace StressFlex.Torus

/-! The rows are A, B and C, the columns are the three meridians.
Edges run first around the rows, then along the meridians. -/

def p : Fin 9 → Vec 3 :=
  ![![1,0,-1], ![0,1,-1], ![-1,-1,-1],
    ![2,0,0], ![0,2,0], ![-2,-2,0],
    ![1,0,1], ![0,1,1], ![-1,-1,1]]

def s : Fin 18 → Fin 9 := ![0,1,2, 3,4,5, 6,7,8, 0,1,2, 3,4,5, 6,7,8]
def t : Fin 18 → Fin 9 := ![1,2,0, 4,5,3, 7,8,6, 3,4,5, 6,7,8, 0,1,2]

def v : Fin 9 → Vec 3 :=
  ![0,0,0, ![0,1,0], ![-1,0,0], ![1,-1,0], 0,0,0]
def w : Fin 18 → ℝ := ![0,0,0, 0,0,0, 0,0,0, -1,0,0, -1,0,0, 1,0,0]
def a : Fin 9 → ℝ := ![-1,0,0, 1,0,0, -1,0,0]

set_option maxHeartbeats 2000000 in
theorem flex : Flex s t p v := by
  constructor
  · intro i
    fin_cases i <;> norm_num [p, v, dotProduct, Fin.sum_univ_succ]
  · intro e
    fin_cases e <;> norm_num [s, t, p, v, dotProduct, Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
theorem stress : Stress s t p w a := by
  intro i
  fin_cases i <;> norm_num [Fin.sum_univ_succ, s, t, w, a] <;>
    funext j <;> fin_cases j <;> norm_num [p]

theorem discrepancy : defect a v = ![0,1,0] := by
  funext j
  fin_cases j <;> norm_num [defect, a, v, Fin.sum_univ_succ]

theorem failure : defect a v ≠ 0 := by
  intro he
  rw [discrepancy] at he
  have h := congrFun he 1
  norm_num at h

end StressFlex.Torus

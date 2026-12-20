module

public import Commutators.Small

/-! The same two cubic equations admit two qualitatively different solutions.
The order of the three slots is Z,X,Y throughout. -/
@[expose] public noncomputable section
open Matrix
namespace GC

def cubics {d : ℕ} (Z X Y : Mat ℚ d) : Prop :=
  let M := Z*X*Y + Z*Y*X + X*Z*Y + X*Y*Z + Y*Z*X + Y*X*Z
  Z^3 + X^3 + Y^3 - (1/3 : ℚ) • M = 0 ∧
  Z^3 + (3 : ℚ) • X^3 - Y^3 - (1/3 : ℚ) • M = 0

theorem cubic_two :
    ∃ Z X Y : Mat ℚ 2, cubics Z X Y ∧ IsUnit (alt ℚ 3 ![Z,X,Y]) ∧
      ∀ m : ℕ, trace (Z^m) = 2 := by
  let X : Mat ℚ 2 := !![0,1;0,0]
  let Y : Mat ℚ 2 := !![0,0;1,0]
  refine ⟨1,X,Y,?_,?_,by simp⟩
  · constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [X,Y,pow_succ,Matrix.one_apply]
  · rw [alt_three,isUnit_iff_isUnit_det,isUnit_iff_ne_zero,det_fin_two]
    norm_num [br,X,Y]

theorem cubic_three :
    ∃ Z X Y : Mat ℚ 3, cubics Z X Y ∧ IsUnit (alt ℚ 3 ![Z,X,Y]) ∧
      alt ℚ 3 ![Z,X,Y] = (2 : ℚ) • 1 ∧ Z^3 = 0 ∧ X^3 = 0 ∧ Y^3 = 0 := by
  let Z : Mat ℚ 3 := !![0,0,0;1,0,0;0,0,0]
  let X : Mat ℚ 3 := !![0,0,1;0,0,0;0,1,0]
  let Y : Mat ℚ 3 := !![0,0,-1;0,0,0;0,1,0]
  have h : alt ℚ 3 ![Z,X,Y] = (2 : ℚ) • 1 := by
    rw [alt_three]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [br,X,Y,Z,Matrix.one_apply]
  refine ⟨Z,X,Y,?_,by rw [h,unit_scale _ (by norm_num)]; exact isUnit_one,h,?_,?_,?_⟩
  · constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [X,Y,Z,pow_succ]
  all_goals (ext i j; fin_cases i <;> fin_cases j <;> norm_num [X,Y,Z,pow_succ])

end GC

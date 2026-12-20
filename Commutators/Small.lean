module

public import Commutators.Binary

/-! Low degrees, the pair expansion, Jacobi and a central commutator. -/
@[expose] public noncomputable section
open Matrix Equiv
namespace GC
variable {K R : Type*} [Field K] [Ring R] [Algebra K R]

theorem alt_zero (A : Fin 0 → R) : alt K 0 A = 1 := by simp [expansion, word]
theorem alt_one (A : Fin 1 → R) : alt K 1 A = A 0 := by simp [expansion, word]

theorem alt_two (A : Fin 2 → R) : alt K 2 A = br (A 0) (A 1) := by
  rw [left_expansion]
  simp [Fin.sum_univ_succ, cof, alt_one, rest, swap_apply_def, Units.smul_def, br, sub_eq_add_neg]

theorem alt_three (A : Fin 3 → R) : alt K 3 A =
    A 0 * br (A 1) (A 2) + A 1 * br (A 2) (A 0) + A 2 * br (A 0) (A 1) := by
  rw [left_expansion]
  simp [Fin.sum_univ_succ, cof, alt_two, rest, swap_apply_def, Units.smul_def, br]
  noncomm_ring

def symmProd (X Y : R) := X*Y + Y*X

theorem alt_four (A : Fin 4 → R) : alt K 4 A =
    symmProd (br (A 0) (A 1)) (br (A 2) (A 3)) -
    symmProd (br (A 0) (A 2)) (br (A 1) (A 3)) +
    symmProd (br (A 0) (A 3)) (br (A 1) (A 2)) := by
  rw [left_expansion]
  simp [Fin.sum_univ_succ, cof, alt_three, rest, swap_apply_def, Units.smul_def, br, symmProd]
  noncomm_ring

theorem jacobi (A B C : R) :
    br A (br B C) + br B (br C A) + br C (br A B) = 0 := by
  unfold br; noncomm_ring

theorem central_of_cross {A B X : R} (ha : br X A = 0) (hb : br X B = 0) :
    br X (br A B) = 0 := by
  have h : br B X = 0 := sub_eq_zero.mpr (sub_eq_zero.mp hb).symm
  simpa [h,ha,show ∀ Y : R, br Y 0 = 0 from fun Y => by simp [br]] using jacobi X A B

theorem two_pairs (A : Fin 4 → R) (Z : R) (h₁ : br (A 0) (A 1) = Z)
    (h₂ : br (A 2) (A 3) = Z) (h₃ : br (A 0) (A 2) = 0) (h₄ : br (A 0) (A 3) = 0) :
    alt K 4 A = 2 * Z^2 := by
  rw [alt_four,h₁,h₂,h₃,h₄]
  simp [symmProd, two_mul, sq]

end GC

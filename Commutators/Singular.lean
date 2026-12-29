module

public import Commutators.Classification
public import Commutators.Odd

/-! The two missing branches of the binary criterion, including characteristic two. -/
@[expose] public noncomputable section
open Matrix
namespace GC
variable {K : Type*} [Field K] {d : ℕ} {a b c e : K}

theorem square_iff (K : Type*) [Field K] (d : ℕ) [NeZero d] :
    (∃ X Y : Mat K d, X*X = 0 ∧ IsUnit (br X Y)) ↔ Even d := by
  constructor
  · rintro ⟨X,Y,h,u⟩
    exact even_of_square_zero h u
  rintro ⟨k,h⟩
  rw [← two_mul] at h
  subst d
  let X : Mat K 2 := !![0,1;0,0]
  let Y : Mat K 2 := !![0,0;1,0]
  have hx : X*X = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hu : IsUnit (br X Y) := by
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,det_fin_two]
    simp [br,X,Y]
  let L := leftCopy K 2 k
  exact ⟨L X,L Y,by rw [← map_mul,hx,map_zero],by simpa [br] using hu.map L⟩

theorem singular_iff [NeZero d] (hs : a*e-b*c = 0)
    (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0)) :
    (∃ A B : Mat K d, quadratic a b c e A B = 0 ∧ IsUnit (br A B)) ↔
      b = c ∧ Even d := by
  constructor
  · rintro ⟨A,B,h,u⟩
    have eq : b = c := by
      by_contra ne
      have t := (quadratic_iff (p:=0) (q:=c-b) (zero_add _)
        ((zero_mul _).trans hs.symm) (sub_ne_zero.mpr (Ne.symm ne)).symm d).mp ⟨A,B,h,u⟩
      rw [zero_pow (NeZero.ne d)] at t
      exact pow_ne_zero d (sub_ne_zero.mpr (Ne.symm ne)) t.symm
    subst c
    refine ⟨rfl,?_⟩
    by_contra no
    obtain ⟨ha,hb,he⟩ := symmetric_odd u (Nat.not_even_iff_odd.mp no) h
    exact hn ⟨ha,hb,hb,he⟩
  rintro ⟨rfl,hd⟩
  obtain ⟨X,Y,hx,hu⟩ := (square_iff K d).mpr hd
  by_cases ha : a = 0
  · subst a
    have hb : b = 0 := by simpa using hs
    subst b
    exact ⟨Y,X,by simp [quadratic,hx],by rw [show br Y X = -br X Y by unfold br; abel]; exact hu.neg⟩
  let A := a⁻¹ • (X-b • Y)
  have hA : a • A + b • Y = X := by simp [A,smul_smul,ha]
  refine ⟨A,Y,?_,?_⟩
  · apply smul_right_injective _ ha
    dsimp only
    rw [smul_zero,← hx,← hA]
    simp only [quadratic,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
    match_scalars <;> first | linear_combination hs | ring
  · have ht : br X Y = a • br A Y := by
      rw [← hA]
      simp only [br,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
      module
    rwa [← unit_scale _ ha,← ht]

open scoped Classical in
theorem binary_iff [NeZero d] (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0)) :
    (∃ A B : Mat K d, quadratic a b c e A B = 0 ∧ IsUnit (br A B)) ↔
      if a*e-b*c = 0 then b = c ∧ Even d
      else ¬ Scalar (step a b c e) ∧ Scalar (step a b c e ^ d) := by
  split
  next hs => exact singular_iff hs hn
  next hs =>
    by_cases hT : Scalar (step a b c e)
    · simp only [hT,not_true_eq_false,false_and,iff_false]
      rintro ⟨A,B,h,u⟩
      obtain ⟨z,hz⟩ := hT
      have ha : a = 0 := by simpa [step] using congrArg (fun M => M 1 0) hz
      have he : e = 0 := by simpa [step] using congrArg (fun M => M 0 1) hz
      have hc : c = z := by simpa [step] using congrArg (fun M => M 0 0) hz
      have hb : -b = z := by simpa [step] using congrArg (fun M => M 1 1) hz
      have h0 : b • br A B = 0 := by
        rw [br,smul_sub,sub_eq_add_neg,← neg_smul,hb,← hc]
        simpa [quadratic,ha,he] using h
      exact hs (by rw [ha,(smul_eq_zero.mp h0).resolve_right u.ne_zero]; simp)
    rw [period_iff hs hT,and_iff_right hT]

end GC

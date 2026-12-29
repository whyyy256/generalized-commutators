module

public import Commutators.Singular
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A second quadratic observable. No square roots are needed for the
mixed-product criterion or the determinant identity. -/
@[expose] public noncomputable section
open Matrix
namespace GC
variable {K : Type*} [Field K] {d : ℕ} {X Y : Mat K d}
variable {a b c e u v : K}

def mixed (u v : K) (X Y : Mat K d) := u • (X*Y) + v • (Y*X)

theorem mixed_det (hx : X*X = 0) (u v t : K) :
    (1 + t • mixed u v X Y).det = (1 + (t*v) • (X*Y)).det * (1 + (t*u) • (X*Y)).det := by
  have e : (Y*X)*(X*Y) = 0 := by rw [mul_assoc,← mul_assoc X,hx,zero_mul,mul_zero]
  have f : 1 + t • mixed u v X Y =
      (1 + (t*v) • (Y*X)) * (1 + (t*u) • (X*Y)) := by
    rw [mixed,add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,e,smul_zero,smul_zero]
    module
  rw [f,det_mul,← smul_mul_assoc,Matrix.det_one_add_mul_comm,mul_smul_comm]

private theorem regular {Z : Mat K d} (h : ∀ x, Z *ᵥ x = 0 → x = 0) : IsUnit Z := by
  rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,ne_eq,← exists_mulVec_eq_zero_iff]
  rintro ⟨x,hx,hz⟩
  exact hx (h x hz)

private theorem mixed_transfer (hx : X*X = 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : IsUnit (mixed b c X Y)) : IsUnit (mixed u v X Y) := by
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr h
  apply regular
  intro x he
  have h1 : (X*Y*X) *ᵥ x = 0 := by
    have t := congrArg (fun z => X *ᵥ z) he
    simp only [← mulVec_mulVec, mixed,add_mulVec,smul_mulVec,mulVec_add,mulVec_smul,
      mulVec_zero] at t
    rw [mulVec_mulVec,hx] at t
    simpa [← mulVec_mulVec,hv] using t
  have h2 : X *ᵥ x = 0 := by
    apply inj
    rw [mulVec_zero,mulVec_mulVec,mixed,add_mul,smul_mul_assoc,smul_mul_assoc,
      mul_assoc Y,hx,mul_zero,smul_zero,add_zero,smul_mulVec,h1,smul_zero]
  have h3 : (X*Y) *ᵥ x = 0 := by
    simpa [mixed,add_mulVec,smul_mulVec,← mulVec_mulVec,h2,hu] using he
  apply inj
  rw [mixed,add_mulVec,smul_mulVec,smul_mulVec,h3,← mulVec_mulVec,h2]
  simp

theorem mixed_iff [NeZero d] (hx : X*X = 0) :
    IsUnit (mixed u v X Y) ↔ u*v ≠ 0 ∧ IsUnit (br X Y) := by
  have he : br X Y = mixed 1 (-1) X Y := by simp [br,mixed,sub_eq_add_neg]
  have nx : ¬ IsUnit X := fun h => (h.mul h).ne_zero hx
  rw [he]
  constructor
  · intro h
    refine ⟨?_,mixed_transfer hx one_ne_zero (neg_ne_zero.mpr one_ne_zero) h⟩
    by_cases hu : u = 0
    · rw [mixed,hu,zero_smul,zero_add,← smul_mul_assoc,unit_factors] at h
      exact (nx h.2).elim
    by_cases hv : v = 0
    · rw [mixed,hv,zero_smul,add_zero,← mul_smul_comm,unit_factors] at h
      exact (nx h.1).elim
    exact mul_ne_zero hu hv
  rintro ⟨h,k⟩
  exact mixed_transfer hx (mul_ne_zero_iff.mp h).1 (mul_ne_zero_iff.mp h).2 k

theorem mixed_exists [NeZero d] :
    (∃ X Y : Mat K d, X*X = 0 ∧ IsUnit (mixed u v X Y)) ↔ u*v ≠ 0 ∧ Even d := by
  constructor
  · rintro ⟨X,Y,hx,h⟩
    obtain ⟨hu,hb⟩ := (mixed_iff hx).mp h
    exact ⟨hu,even_of_square_zero hx hb⟩
  rintro ⟨h,hd⟩
  obtain ⟨X,Y,hx,hb⟩ := (square_iff K d).mpr hd
  exact ⟨X,Y,hx,(mixed_iff hx).mpr ⟨h,hb⟩⟩

theorem mixed_jordan [CharZero K] [NeZero d] (h : X*X = a • br X Y) (ha : a ≠ 0) :
    ¬ IsUnit (mixed u v X Y) := by
  intro hm
  have hu : IsUnit X := by
    apply regular
    intro x hx
    have he := congrArg (fun M => M *ᵥ x) h
    have ht : (X*Y) *ᵥ x = 0 := by
      simpa [br,smul_mulVec,sub_mulVec,← mulVec_mulVec,hx,ha] using he.symm
    apply mulVec_injective_iff_isUnit.mpr hm
    simp [mixed,add_mulVec,smul_mulVec,ht,← mulVec_mulVec,hx]
  have hb : br X (a • Y) = X*X := by rw [h,br,br,mul_smul_comm,smul_mul_assoc,smul_sub]
  exact (Nat.cast_ne_zero.mpr (NeZero.ne d)) (translation_size hb (hb.symm ▸ hu.mul hu))

def scalarForm (a b c e x y : K) := a*x^2 + (b+c)*x*y + e*y^2

theorem same_direction (X : Mat K d) (x y : K) :
    quadratic a b c e (x • X) (y • X) = scalarForm a b c e x y • X^2 := by
  simp only [quadratic,scalarForm,pow_two,smul_mul_assoc,mul_smul_comm]
  module

theorem all_squares [IsAlgClosed K] {f g h i x y : K}
    (hz : scalarForm a b c e x y = 0) (hn : scalarForm f g h i x y ≠ 0) (M : Mat K d) :
    ∃ A B, quadratic a b c e A B = 0 ∧ quadratic f g h i A B = M^2 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (scalarForm f g h i x y)⁻¹ zero_lt_two
  refine ⟨x • r • M,y • r • M,?_,?_⟩
  · rw [same_direction,hz,zero_smul]
  rw [same_direction,smul_pow,hr,smul_smul,mul_inv_cancel₀ hn,one_smul]

theorem observable_change (f g h i r s : K) (X Y : Mat K d)
    (he : quadratic a b c e X Y = 0) :
    quadratic (r*f+s*a) (r*g+s*b) (r*h+s*c) (r*i+s*e) X Y =
      r • quadratic f g h i X Y := by
  conv => rhs; rw [← add_zero (r • _),← smul_zero s,← he]
  unfold quadratic
  module

theorem observable_bracket (r s : K) (X Y : Mat K d)
    (he : quadratic a b c e X Y = 0) :
    quadratic (r*a) (r*b+s) (r*c-s) (r*e) X Y = s • br X Y := by
  conv => rhs; rw [← add_zero (s • _),← smul_zero r,← he]
  unfold quadratic br
  module

end GC

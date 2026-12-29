module

public import Commutators.Observable
public import Commutators.Units

/-! A prescribed nonzero scalar value of a second binary quadratic form. -/
@[expose] public noncomputable section
open Matrix
namespace GC
variable {K : Type*} [Field K] {d : ℕ} [NeZero d]
variable {a b c e f g h i u v r : K} {A B : Mat K d}

theorem mixed_scalar (hr : r ≠ 0) :
    (∃ X Y : Mat K d, X*X = 0 ∧ mixed u v X Y = r • (1 : Mat K d)) ↔
      u = v ∧ u ≠ 0 ∧ Even d := by
  constructor
  · rintro ⟨X,Y,hx,hm⟩
    have hu : IsUnit (mixed u v X Y) := by rw [hm,unit_scale _ hr]; exact isUnit_one
    obtain ⟨hp,hb⟩ := (mixed_iff hx).mp hu
    refine ⟨?_,(mul_ne_zero_iff.mp hp).1,even_of_square_zero hx hb⟩
    have nz : X ≠ 0 := fun z => hb.ne_zero (by simp [br,z])
    have l := congrArg (· * X) hm
    have m := congrArg (X * ·) hm
    simp only [mixed,add_mul,smul_mul_assoc,mul_assoc Y,hx,mul_zero,smul_zero,
      add_zero,one_mul] at l
    simp only [mixed,mul_add,mul_smul_comm,← mul_assoc,hx,zero_mul,smul_zero,
      zero_add,mul_one] at m
    have nn : X*Y*X ≠ 0 := fun z => (smul_ne_zero hr nz) (l.symm.trans (by rw [z,smul_zero]))
    exact smul_left_injective _ nn (l.trans m.symm)
  rintro ⟨rfl,hu,hd⟩
  obtain ⟨X,Y,hx,hb⟩ := (square_iff K d).mpr hd
  obtain ⟨Z,_,hz⟩ := normalize_pair hx hb
  refine ⟨X,(r/u) • Z,hx,?_⟩
  rw [mixed,mul_smul_comm,smul_mul_assoc,← smul_add,← smul_add,hz,smul_smul,
    mul_div_cancel₀ _ hu]

omit [NeZero d] in
private theorem square_reduction (hd : a*e-b*b = 0) :
    (a • A+b • B)*(a • A+b • B) = a • quadratic a b b e A B := by
  simp only [quadratic,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  match_scalars <;> first | linear_combination -hd | ring

omit [NeZero d] in
private theorem mixed_reduction (hd : a*e-b*b = 0) (he : ¬ escape a b b e f g h i)
    (hf : quadratic a b b e A B = 0) :
    a^2 • quadratic f g h i A B = mixed (a*g-f*b) (a*h-f*b) (a • A+b • B) B := by
  have hz : scalarForm f g h i (-b) a = 0 := by
    by_contra z
    exact he ⟨-b,a,by unfold scalarForm; linear_combination a*hd,z⟩
  unfold scalarForm at hz
  rw [← sub_eq_zero,← smul_zero (a*f),← hf]
  simp only [quadratic,mixed,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  match_scalars <;> first | linear_combination hz - f*hd | ring

omit [NeZero d] in
theorem distinct_observable {p q : K} (ha : a ≠ 0) (hs : p+q = c-b)
    (hp : p*q = a*e-b*c) (hne : p ≠ q)
    (he : ¬ escape a b c e f g h i) (hf : quadratic a b c e A B = 0) :
    a • quadratic f g h i A B = (a*g-f*b) • br A B := by
  have root (z w : K) (s : z+w = c-b) (k : z*w = a*e-b*c) :
      scalarForm f g h i (-(b+z)) a = 0 := by
    by_contra h0
    exact he ⟨_,_,by unfold scalarForm; linear_combination a*z*s - a*k,h0⟩
  have rt := root p q hs hp
  have rq := root q p (by rwa [add_comm]) (by rwa [mul_comm])
  unfold scalarForm at rt rq
  have uv : (a*g-f*b)+(a*h-f*c) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination -rt + rq + f*(p-q)*hs
  have ie : a*i-f*e = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination rt + (b+p)*uv - f*p*hs + f*hp
  rw [← sub_eq_zero,← smul_zero f,← hf]
  unfold quadratic br
  match_scalars <;> first | linear_combination uv | linear_combination ie | ring

private theorem leading_identity [CharZero K] [IsAlgClosed K] (ha : a ≠ 0)
    (he : ¬ escape a b c e f g h i) :
    (∃ A B : Mat K d, quadratic a b c e A B = 0 ∧ quadratic f g h i A B = 1) ↔
    a*e-b*c = 0 ∧ b = c ∧ g = h ∧ f*i-g*h ≠ 0 ∧ Even d := by
  constructor
  · rintro ⟨A,B,hf,hg⟩
    obtain ⟨hu,_,hd⟩ := (observable_iff (fun z => ha z.1) he hf).mp
      (show IsUnit (quadratic f g h i A B) by rw [hg]; exact isUnit_one)
    obtain ⟨p,q,hs,hp⟩ := parameters a b c e
    have nd : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have eq : p = q := by
      by_contra ne
      have ht := congrArg Matrix.trace (distinct_observable ha hs hp ne he hf)
      rw [hg,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul,trace_smul,br,trace_sub,
        trace_mul_comm,sub_self,smul_zero] at ht
      exact mul_ne_zero ha nd ht
    subst q
    have z : p = 0 := by
      by_contra nz
      exact nd (repeated_size hs hp nz hf hu)
    subst p
    have bc : c = b := sub_eq_zero.mp (hs.symm.trans (zero_add _))
    subst c
    have det := hp.symm.trans (zero_mul _)
    have hx := square_reduction (A:=A) (B:=B) det
    rw [hf,smul_zero] at hx
    have hv := mixed_reduction det he hf
    rw [hg] at hv
    obtain ⟨eq,_,ev⟩ := (mixed_scalar (pow_ne_zero 2 ha)).mp ⟨_,_,hx,hv.symm⟩
    exact ⟨det,rfl,mul_left_cancel₀ ha (sub_left_inj.mp eq),hd.resolve_left (not_not.mpr det),ev⟩
  rintro ⟨det,rfl,rfl,hd,ev⟩
  have hz : scalarForm f g g i (-b) a = 0 := by
    by_contra z
    exact he ⟨_,_,by unfold scalarForm; linear_combination a*det,z⟩
  unfold scalarForm at hz
  have nn : a*g-f*b ≠ 0 := by
    intro z
    apply mul_ne_zero (pow_ne_zero 2 ha) hd
    linear_combination f*hz - (a*g-f*b)*z
  obtain ⟨X,B,hx,hm⟩ := (mixed_scalar (d:=d) (pow_ne_zero 2 ha)).mpr ⟨rfl,nn,ev⟩
  let A := a⁻¹ • (X-b • B)
  have hA : a • A + b • B = X := by simp [A,smul_smul,ha]
  have hf : quadratic a b b e A B = 0 := by
    apply smul_right_injective _ ha
    dsimp only
    rw [← square_reduction det,hA,hx,smul_zero]
  refine ⟨A,B,hf,?_⟩
  apply smul_right_injective _ (pow_ne_zero 2 ha)
  dsimp only
  rw [mixed_reduction det he hf,hA,hm]

theorem observable_identity [IsAlgClosed K] [CharZero K] (d : ℕ) [NeZero d]
    (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0)) :
    (∃ A B : Mat K d, quadratic a b c e A B = 0 ∧ quadratic f g h i A B = 1) ↔
    escape a b c e f g h i ∨ (a*e-b*c = 0 ∧ b = c ∧ g = h ∧ f*i-g*h ≠ 0 ∧ Even d) := by
  by_cases he : escape a b c e f g h i
  · refine iff_of_true ?_ (.inl he)
    obtain ⟨x,y,hz,hr⟩ := he
    obtain ⟨A,B,hf,hg⟩ := all_squares hz hr (1 : Mat K d)
    exact ⟨A,B,hf,by rw [hg,one_pow]⟩
  rw [or_iff_right he]
  by_cases ha : a ≠ 0
  · exact leading_identity ha he
  obtain rfl := not_ne_iff.mp ha
  by_cases ee : e ≠ 0
  · have flip (a b c e x y : K) : scalarForm a b c e x y = scalarForm e c b a y x := by
      unfold scalarForm; ring
    have no : ¬ escape e c b 0 i h g f := by
      rintro ⟨x,y,k,j⟩
      exact he ⟨y,x,by rw [flip]; exact k,by rw [flip]; exact j⟩
    have flipQ (a b c e : K) (A B : Mat K d) : quadratic e c b a B A = quadratic a b c e A B :=
      by unfold quadratic; abel
    have t := leading_identity (d:=d) ee no
    rw [mul_comm e 0,mul_comm c b,mul_comm i f,mul_comm h g,eq_comm (a:=c) (b:=b),
      eq_comm (a:=h) (b:=g)] at t
    rw [← t]
    constructor <;> rintro ⟨A,B,u,v⟩ <;> exact ⟨B,A,by rw [flipQ,u],by rw [flipQ,v]⟩
  obtain rfl := not_ne_iff.mp ee
  constructor
  · rintro ⟨A,B,hf,hg⟩
    have hz (x y : K) (k : (b+c)*x*y = 0) : scalarForm f g h i x y = 0 :=
      by_contra fun z => he ⟨x,y,by simpa [scalarForm] using k,z⟩
    have h0 : f = 0 := by simpa [scalarForm] using hz 1 0 (by simp)
    have hi : i = 0 := by simpa [scalarForm] using hz 0 1 (by simp)
    subst f i
    have tr (b c : K) : trace (quadratic 0 b c 0 A B) = (b+c)*trace (A*B) := by
      simp [quadratic,trace_mul_comm B A,add_mul]
    have ht := congrArg Matrix.trace hf
    have ht' := congrArg Matrix.trace hg
    rw [tr,trace_zero] at ht
    rw [tr,trace_one,Fintype.card_fin] at ht'
    exfalso
    apply Nat.cast_ne_zero (R:=K) |>.mpr (NeZero.ne d)
    rw [← ht']
    rcases mul_eq_zero.mp ht with h1|h2
    · have hh : g+h = 0 := by simpa [scalarForm] using hz 1 1 (by simp [h1])
      rw [hh,zero_mul]
    rw [h2,mul_zero]
  rintro ⟨det,rfl,_⟩
  have hb : b = 0 := by simpa using det
  exact (hn ⟨rfl,hb,hb,rfl⟩).elim

end GC

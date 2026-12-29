module

public import Commutators.Values

/-! Invertibility of a second quadratic observable on the zero set
of a nonzero binary relation, over algebraically closed fields of characteristic zero. -/
@[expose] public noncomputable section
open Matrix
namespace GC
variable {K : Type*} [Field K] {d : ℕ} [NeZero d]
variable {a b c e f g h i : K} {A B : Mat K d}

def parallel (a b c e f g h i : K) :=
  ∃ s : K, f = s*a ∧ g = s*b ∧ h = s*c ∧ i = s*e

def escape (a b c e f g h i : K) :=
  ∃ x y, scalarForm a b c e x y = 0 ∧ scalarForm f g h i x y ≠ 0

private theorem not_parallel (ha : quadratic a b c e A B = 0)
    (u : IsUnit (quadratic f g h i A B)) : ¬ parallel a b c e f g h i := by
  rintro ⟨s,rfl,rfl,rfl,rfl⟩
  apply u.ne_zero
  rw [← smul_zero s,← ha]
  unfold quadratic
  module

private theorem split_observable [IsAlgClosed K] [CharZero K]
    (ha : a ≠ 0) (he : ¬ escape a b c e f g h i) (hf : quadratic a b c e A B = 0) :
    IsUnit (quadratic f g h i A B) ↔
      IsUnit (br A B) ∧ ¬ parallel a b c e f g h i ∧
        (a*e-b*c ≠ 0 ∨ f*i-g*h ≠ 0) := by
  obtain ⟨p,q,hs,hp⟩ := parameters a b c e
  let t := b+p
  let X := a • A + t • B
  let u := a*g-f*b
  let v := a*h-f*c
  have root (z w : K) (s : z+w = c-b) (k : z*w = a*e-b*c) :
      scalarForm f g h i (-(b+z)) a = 0 := by
    by_contra h0
    apply he
    refine ⟨_,_,?_,h0⟩
    unfold scalarForm
    linear_combination a*z*s - a*k
  have rt : scalarForm f g h i (-t) a = 0 := root p q hs hp
  have rq := root q p (by rw [add_comm,hs]) (by rw [mul_comm,hp])
  unfold scalarForm at rt rq
  have ut : t*t - (b+c)*t + a*e = 0 := by
    unfold t
    linear_combination p*hs - hp
  have rel : X*X = p • (X*B) - q • (B*X) := by
    rw [← sub_eq_zero,← smul_zero a,← hf]
    simp only [X,t,quadratic,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
    match_scalars <;> first | linear_combination a*hs | linear_combination -a*hs |
      linear_combination b*hs + hp | ring
  have hb : br X B = a • br A B := by
    simp only [X,br,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]; module
  have formula : a^2 • quadratic f g h i A B = mixed u v X B := by
    rw [← sub_eq_zero,← smul_zero (a*f),← hf]
    simp only [quadratic,mixed,X,u,v,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
    match_scalars <;> first | linear_combination rt - f*ut | ring
  have hm : IsUnit (quadratic f g h i A B) ↔ IsUnit (mixed u v X B) := by
    rw [← formula,unit_scale _ (pow_ne_zero _ ha)]
  have npar (H : ¬ parallel a b c e f g h i) (hu : u = 0) (hv : v = 0) : False := by
    apply H
    unfold u at hu
    unfold v at hv
    refine ⟨f/a,by field_simp,?_,?_,?_⟩
    · field_simp; linear_combination hu
    · field_simp; linear_combination hv
    · field_simp
      apply mul_left_cancel₀ ha
      linear_combination rt - f*ut + t*hu + t*hv
  by_cases eq : p = q
  · subst q
    rw [← smul_sub,← show br X B = X*B-B*X from rfl] at rel
    by_cases z : p = 0
    · subst p
      rw [zero_smul] at rel
      have bc : c = b := sub_eq_zero.mp (by rw [← hs,add_zero])
      subst c
      have det : u*v = -(a^2)*(f*i-g*h) := by
        unfold u v t at *
        linear_combination f*rt
      rw [← hp,zero_mul,hm,mixed_iff rel,det,hb,unit_scale _ ha]
      simp only [ne_eq,mul_eq_zero,neg_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),
        ha,false_or,not_true_eq_false]
      constructor
      · rintro ⟨k,j⟩
        exact ⟨j,not_parallel hf (hm.mpr ((mixed_iff rel).mpr
          ⟨by rw [det]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ ha)) k,
            by rw [hb,unit_scale _ ha]; exact j⟩)),k⟩
      exact fun h => ⟨h.2.2,h.1⟩
    have no := mixed_jordan (u := u) (v := v) rel z
    have no' : ¬ IsUnit (br A B) := by
      intro e
      exact (Nat.cast_ne_zero.mpr (NeZero.ne d)) (repeated_size hs hp z hf e)
    simp [hm,no,no']
  have uv : u+v = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr eq)
    unfold u v t at *
    linear_combination -rt + rq + f*(p-q)*hs
  have val : mixed u v X B = u • br X B := by
    rw [mixed,show v = -u by exact eq_neg_of_add_eq_zero_left (add_comm u v ▸ uv),neg_smul,
      br,smul_sub,sub_eq_add_neg]
  constructor
  · intro H
    have t' := hm.mp H
    rw [val,hb] at t'
    have hu : u ≠ 0 := fun z => t'.ne_zero (by rw [z,zero_smul])
    rw [unit_scale _ hu,unit_scale _ ha] at t'
    refine ⟨t',not_parallel hf H,.inl ?_⟩
    intro k
    have bc : c = b := (singular_iff k (fun z => ha z.1)).mp ⟨A,B,hf,t'⟩ |>.1.symm
    rw [bc,sub_self] at hs
    rw [k] at hp
    apply eq
    rcases mul_eq_zero.mp hp with rfl|rfl <;> simp_all
  rintro ⟨hu,np,_⟩
  have hn : u ≠ 0 := fun z => npar np z (by rwa [z,zero_add] at uv)
  rw [hm,val,unit_scale _ hn,hb,unit_scale _ ha]
  exact hu

private theorem pure_mixed (hn : ¬ (b = 0 ∧ c = 0))
    (he : ¬ escape 0 b c 0 f g h i) (hf : quadratic 0 b c 0 A B = 0) :
    IsUnit (quadratic f g h i A B) ↔
      IsUnit (br A B) ∧ ¬ parallel 0 b c 0 f g h i ∧
      (0*0-b*c ≠ 0 ∨ f*i-g*h ≠ 0) := by
  have hz (x y : K) (e : (b+c)*x*y = 0) : scalarForm f g h i x y = 0 :=
    by_contra fun k => he ⟨x,y,by simpa [scalarForm] using e,k⟩
  have h0 : f = 0 := by simpa [scalarForm] using hz 1 0 (by simp)
  have hi : i = 0 := by simpa [scalarForm] using hz 0 1 (by simp)
  subst f i
  by_cases hs : b+c = 0
  · have ht : g+h = 0 := by simpa [scalarForm] using hz 1 1 (by simp [hs])
    have hb : b ≠ 0 := fun e => hn ⟨e,by simpa [e] using hs⟩
    have hp : parallel 0 b c 0 0 g h 0 := by
      have hc : c = -b := eq_neg_of_add_eq_zero_left ((add_comm b c).symm.trans hs)
      have hh : h = -g := eq_neg_of_add_eq_zero_left ((add_comm g h).symm.trans ht)
      exact ⟨g/b,by simp,by field_simp,by rw [hh,hc,mul_neg,div_mul_cancel₀ _ hb],by simp⟩
    exact iff_of_false (fun H => not_parallel hf H hp) (fun H => H.2.1 hp)
  let t := (g+h)/(b+c)
  let s := g - t*b
  have hh : h = t*c-s := by
    have z : t*(b+c) = g+h := div_mul_cancel₀ _ hs
    unfold s; linear_combination -z
  have hv : quadratic 0 g h 0 A B = s • br A B := by
    have ht := observable_bracket t s A B hf
    rwa [mul_zero,show t*b+s = g by unfold s; ring,← hh] at ht
  constructor
  · intro H
    have np := not_parallel hf H
    rw [hv] at H
    have sn : s ≠ 0 := fun e => H.ne_zero (by rw [e,zero_smul])
    rw [unit_scale _ sn] at H
    refine ⟨H,np,.inl ?_⟩
    intro z
    have bc := ((singular_iff z (fun k => hn ⟨k.2.1,k.2.2.1⟩)).mp ⟨A,B,hf,H⟩).1
    subst c
    have hb : b = 0 := by simpa using z
    exact hn ⟨hb,hb⟩
  rintro ⟨H,np,_⟩
  have sn : s ≠ 0 := by
    intro z
    exact np ⟨t,by simp,sub_eq_zero.mp z,by rw [hh,z,sub_zero],by simp⟩
  rwa [hv,unit_scale _ sn]

omit [NeZero d] in
private theorem flip_form (a b c e : K) (A B : Mat K d) :
    quadratic e c b a B A = quadratic a b c e A B := by unfold quadratic; abel

theorem observable_iff [IsAlgClosed K] [CharZero K]
    (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0))
    (he : ¬ escape a b c e f g h i) (hf : quadratic a b c e A B = 0) :
    IsUnit (quadratic f g h i A B) ↔
      IsUnit (br A B) ∧ ¬ parallel a b c e f g h i ∧
        (a*e-b*c ≠ 0 ∨ f*i-g*h ≠ 0) := by
  by_cases ha : a = 0
  · by_cases ee : e = 0
    · subst a e
      exact pure_mixed (fun z => hn ⟨rfl,z.1,z.2,rfl⟩) he hf
    have et (a b c e x y : K) : scalarForm a b c e x y = scalarForm e c b a y x := by
      unfold scalarForm; ring
    have h' : ¬ escape e c b a i h g f := by
      rintro ⟨x,y,k,j⟩
      exact he ⟨y,x,by rw [et]; exact k,by rw [et]; exact j⟩
    have pe : parallel e c b a i h g f ↔ parallel a b c e f g h i := by
      unfold parallel
      exact exists_congr fun _ => by tauto
    have t := split_observable ee h' (A := B) (B := A) (by rw [flip_form,hf])
    rwa [flip_form,pe,mul_comm e a,mul_comm c b,mul_comm i f,mul_comm h g,
      show br B A = -br A B by unfold br; abel,show IsUnit (-br A B) ↔ IsUnit (br A B) by simp] at t
  exact split_observable ha he hf

theorem observable_exists [IsAlgClosed K] [CharZero K]
    (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0)) :
    (∃ A B : Mat K d, quadratic a b c e A B = 0 ∧ IsUnit (quadratic f g h i A B)) ↔
    escape a b c e f g h i ∨
      ((∃ A B : Mat K d, quadratic a b c e A B = 0 ∧ IsUnit (br A B)) ∧
        ¬ parallel a b c e f g h i ∧ (a*e-b*c ≠ 0 ∨ f*i-g*h ≠ 0)) := by
  constructor
  · rintro ⟨A,B,hf,u⟩
    by_cases he : escape a b c e f g h i
    · exact .inl he
    obtain ⟨hb,k⟩ := (observable_iff hn he hf).mp u
    exact .inr ⟨⟨A,B,hf,hb⟩,k⟩
  intro H
  by_cases he : escape a b c e f g h i
  · obtain ⟨x,y,hz,hr⟩ := he
    obtain ⟨A,B,hf,hg⟩ := all_squares hz hr (1 : Mat K d)
    exact ⟨A,B,hf,by rw [hg,one_pow]; exact isUnit_one⟩
  obtain ⟨⟨A,B,hf,hb⟩,k⟩ := H.resolve_left he
  exact ⟨A,B,hf,(observable_iff hn he hf).mpr ⟨hb,k⟩⟩

open scoped Classical in
theorem observable_binary [IsAlgClosed K] [CharZero K] (d : ℕ) [NeZero d]
    (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0)) :
    (∃ A B : Mat K d, quadratic a b c e A B = 0 ∧ IsUnit (quadratic f g h i A B)) ↔
    escape a b c e f g h i ∨
      ((if a*e-b*c = 0 then b = c ∧ Even d
        else ¬ Scalar (step a b c e) ∧ Scalar (step a b c e ^ d)) ∧
        ¬ parallel a b c e f g h i ∧ (a*e-b*c ≠ 0 ∨ f*i-g*h ≠ 0)) := by
  rw [observable_exists hn,binary_iff hn]

open scoped Classical in
theorem anticommutator_binary [IsAlgClosed K] [CharZero K] (d : ℕ) [NeZero d]
    (hn : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0)) :
    (∃ A B : Mat K d, quadratic a b c e A B = 0 ∧ IsUnit (A*B+B*A)) ↔
    (∃ x y, scalarForm a b c e x y = 0 ∧ x*y ≠ 0) ∨
      ((if a*e-b*c = 0 then b = c ∧ Even d
        else ¬ Scalar (step a b c e) ∧ Scalar (step a b c e ^ d)) ∧
        ¬ parallel a b c e 0 1 1 0) := by
  have hs (x y : K) : scalarForm 0 1 1 0 x y ≠ 0 ↔ x*y ≠ 0 := by
    simp [scalarForm,mul_eq_zero,show (1:K)+1 ≠ 0 by norm_num]
  have he : escape a b c e 0 1 1 0 ↔ ∃ x y, scalarForm a b c e x y = 0 ∧ x*y ≠ 0 := by
    simp only [escape,hs]
  have t := observable_binary (f:=0) (g:=1) (h:=1) (i:=0) d hn
  rw [he] at t
  simpa [quadratic] using t

end GC

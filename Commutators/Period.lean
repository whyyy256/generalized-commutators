module

public import Commutators.Quadratic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The projective period criterion over arbitrary fields, including
characteristic two. The forward implication uses an algebraic closure.
The reverse implication constructs weights in the original field. -/
@[expose] public noncomputable section
open Matrix
namespace GC
variable {K : Type*} [Field K] {a b c e p q : K} {d : ℕ}

def step (a b c e : K) : Mat K 2 := !![c,e;-a,-b]

def Scalar (S : Mat K 2) := ∃ z : K, S = z • (1 : Mat K 2)

open Polynomial in
theorem parameters [IsAlgClosed K] (a b c e : K) :
    ∃ p q : K, p+q = c-b ∧ p*q = a*e-b*c := by
  let f := C (1 : K) * X^2 + C (b-c) * X + C (a*e-b*c)
  have hn : f.natDegree = 2 := natDegree_quadratic one_ne_zero
  obtain ⟨p,hp⟩ := IsAlgClosed.exists_root f (fun h => by
    rw [natDegree_eq_of_degree_eq_some h] at hn; contradiction)
  simp only [IsRoot,f,eval_add,eval_mul,eval_C,eval_pow,eval_X,one_mul] at hp
  exact ⟨p,c-b-p,by ring,by linear_combination -hp⟩

theorem comm_trace {X Y C : Mat K d} {r : K} (hc : IsUnit C)
    (hx : Commute C X) (h : br X Y = r • C) : r * (d : K) = 0 := by
  have e := (isUnit_iff_isUnit_det _).mp hc
  have t : X*C⁻¹ = C⁻¹*X := by
    apply hc.mul_left_cancel
    rw [← mul_assoc,hx.eq,mul_assoc,mul_nonsing_inv _ e,← mul_assoc,mul_nonsing_inv _ e,
      one_mul,mul_one]
  have k := congrArg (fun M => trace (C⁻¹*M)) h
  rw [br,mul_sub,← mul_assoc,← t,mul_assoc,trace_sub,trace_mul_comm X, mul_assoc C⁻¹,
    sub_self,mul_smul_comm,nonsing_inv_mul _ e,trace_smul,smul_eq_mul,trace_one,
    Fintype.card_fin] at k
  exact k.symm

theorem repeated_size [NeZero d] (hs : p+p = c-b) (hp : p*p = a*e-b*c)
    (h0 : p ≠ 0) {A B : Mat K d} (h : quadratic a b c e A B = 0) (u : IsUnit (br A B)) :
    (d : K) = 0 := by
  obtain ⟨x,y,z,w,ha,hb,hc,he⟩ := factor (show a*e = (b+p)*(c-p) by
    linear_combination -hp + p * hs)
  let X := x • A + y • B
  obtain ⟨h₁,h₂⟩ := products hs ha hb hc he A B
  rw [h,zero_add] at h₁ h₂
  have hx : Commute (br A B) X := by
    apply smul_right_injective _ h0
    change p • (br A B * X) = p • (X * br A B)
    rw [← smul_mul_assoc,← mul_smul_comm,← h₁,mul_assoc, h₂,h₁]
  have hx' : x * (d : K) = 0 := comm_trace (Y:=B) u hx (by
    unfold X br
    rw [add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,smul_sub]
    abel)
  have hy' : (-y) * (d : K) = 0 := comm_trace (Y:=A) u hx (by
    unfold X br
    rw [add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
      neg_smul,smul_sub]
    abel)
  by_contra hd
  have hxy := (mul_eq_zero.mp hx').resolve_right hd
  have hyy := neg_eq_zero.mp ((mul_eq_zero.mp hy').resolve_right hd)
  have hn := ((unit_scale _ h0).mpr u).ne_zero
  exact hn (by rw [← h₁,hxy,hyy]; simp)

private theorem scalar_power {S : Mat K 2} (h : (S-p • 1)*S = q • (S-p • 1))
    (n : ℕ) (hpq : p^n = q^n) (he : p=q → (n : K) = 0) : Scalar (S^n) := by
  have e (k : ℕ) : S^(k+1) = p^(k+1) • (1 : Mat K 2) +
      (∑ j ∈ Finset.range (k+1), p^j * q^(k-j)) • (S-p • 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : (∑ j ∈ Finset.range (k+1+1), p^j * q^(k+1-j)) =
          (∑ j ∈ Finset.range (k+1), p^j * q^(k-j)) * q + p^(k+1) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun j hj => by
          rw [show k+1-j = k-j+1 by have := Finset.mem_range.mp hj; omega,pow_succ,mul_assoc]
      rw [pow_succ S (k+1), ih, add_mul,smul_mul_assoc,one_mul,
        smul_mul_assoc,h,hs,pow_succ p (k+1)]
      module
  cases n with
  | zero => exact ⟨1, by simp⟩
  | succ n =>
    refine ⟨p^(n+1),?_⟩
    rw [e]
    suffices (∑ j ∈ Finset.range (n+1), p^j * q^(n-j)) = 0 by rw [this,zero_smul,add_zero]
    by_cases hne : p = q
    · have hn := he hne
      subst q
      have hs (i : ℕ) (hi : i ∈ Finset.range (n+1)) : p^i * p^(n-i) = p^n :=
        by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      rw [Finset.sum_congr rfl hs, Finset.sum_const, Finset.card_range,nsmul_eq_mul,hn,zero_mul]
    have t := geom_sum₂_mul p q (n+1)
    rw [hpq,sub_self] at t
    simp only [Nat.add_sub_cancel] at t
    exact (mul_eq_zero.mp t).resolve_right (sub_ne_zero.mpr hne)

private theorem closed_power [IsAlgClosed K] [NeZero d] (hK : a*e-b*c ≠ 0)
    {A B : Mat K d} (h : quadratic a b c e A B = 0) (u : IsUnit (br A B)) :
    Scalar (step a b c e ^ d) := by
  obtain ⟨p,q,hs,hp⟩ := parameters a b c e
  have ht : (step a b c e - p • 1) * step a b c e = q • (step a b c e - p • 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [step, Matrix.mul_apply,Fin.sum_univ_two, Matrix.one_apply] <;>
      first | linear_combination hp - c * hs | linear_combination -e * hs |
        linear_combination a * hs | linear_combination hp + b * hs
  apply scalar_power ht
  · by_cases e : p = q
    · rw [e]
    exact (quadratic_iff hs hp e d).mp ⟨A,B,h,u⟩
  intro eq
  subst q
  exact repeated_size hs hp (fun z => hK (by rw [← hp,z,zero_mul])) h u

theorem necessary_power [NeZero d] (hK : a*e-b*c ≠ 0)
    {A B : Mat K d} (h : quadratic a b c e A B = 0) (u : IsUnit (br A B)) :
    Scalar (step a b c e ^ d) := by
  let L := AlgebraicClosure K
  let f := algebraMap K L
  let φ : Mat K d →+* Mat L d := f.mapMatrix
  have sm (r : K) (M : Mat K d) : φ (r • M) = f r • φ M := by
    ext; simp [φ]
  have hh : quadratic (f a) (f b) (f c) (f e) (φ A) (φ B) = 0 := by
    simpa only [quadratic,map_add,map_mul,sm,map_zero] using congrArg φ h
  have uh : IsUnit (br (φ A) (φ B)) := by simpa only [br,map_sub,map_mul] using u.map φ
  have hk : f a*f e - f b*f c ≠ 0 := by
    rw [← map_mul,← map_mul,← map_sub]; exact (map_ne_zero_iff f f.injective).mpr hK
  obtain ⟨z,hz⟩ := closed_power hk hh uh
  have ht : f.mapMatrix (step a b c e) = step (f a) (f b) (f c) (f e) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [step]
  rw [← ht,← map_pow] at hz
  let S := step a b c e ^ d
  have hz' : f (S 0 0) = z := by simpa [S] using congrArg (fun M => M 0 0) hz
  refine ⟨S 0 0,?_⟩
  apply Matrix.map_injective f.injective
  change f.mapMatrix S = _
  rw [hz,← hz']
  ext i j; by_cases he : i = j <;> simp [he]

def weight (a b c e : K) (v : Fin 2 → K) :=
  a*v 0^2 + (b+c)*v 0*v 1 + e*v 1^2

private theorem start (hT : ¬ Scalar (step a b c e)) :
    ∃ v, weight a b c e v ≠ 0 := by
  by_contra! h
  have ha : a = 0 := by simpa [weight] using h ![1,0]
  have he : e = 0 := by simpa [weight] using h ![0,1]
  have hb : b+c = 0 := by simpa [weight,ha,he] using h ![1,1]
  apply hT
  refine ⟨c,?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [step,ha,he,eq_neg_of_add_eq_zero_left hb]

theorem sufficient_power (hK : a*e-b*c ≠ 0) (hT : ¬ Scalar (step a b c e))
    (hd : Scalar (step a b c e ^ d)) :
    ∃ A B : Mat K d, quadratic a b c e A B = 0 ∧ IsUnit (br A B) := by
  obtain ⟨v,hv⟩ := start hT
  let T := step a b c e
  let w (j : ℕ) := (T^j) *ᵥ v
  have recw (j) : w (j+1) = T *ᵥ w j := by simp [w,pow_succ',mulVec_mulVec]
  have hw (j) : weight a b c e (w j) ≠ 0 := by
    induction j with
    | zero => simpa [w] using hv
    | succ j ih =>
      have ew : weight a b c e (w (j+1)) = (a*e-b*c) * weight a b c e (w j) := by
        rw [recw]
        simp [T,step,weight,mulVec,dotProduct,Fin.sum_univ_two]; ring
      rw [ew]; exact mul_ne_zero hK ih
  obtain ⟨z,hz⟩ := hd
  have hz0 : z ≠ 0 := by
    intro e'
    have hz' := hw d
    simp [w,T,hz,e',weight] at hz'
  let r := finRotate d
  have adj (i : Fin d) : ∃ t : K, t ≠ 0 ∧ T *ᵥ w i.val = t • w (r i).val := by
    rw [← recw]
    unfold r
    cases d with
    | zero => exact i.elim0
    | succ n =>
      rw [coe_finRotate]
      split
      · subst i
        exact ⟨z,hz0,by simp [w,T,hz,smul_mulVec]⟩
      · exact ⟨1,one_ne_zero,by simp⟩
  let x (i : Fin d) := w i.val 0
  let y (i : Fin d) := w i.val 1
  have localEq (i : Fin d) : ∃ t : K, t ≠ 0 ∧
      c*x i+e*y i = t*x (r i) ∧ -a*x i-b*y i = t*y (r i) := by
    obtain ⟨t,ht,h⟩ := adj i
    refine ⟨t,ht,?_,?_⟩
    · simpa [T,step,mulVec,dotProduct,Fin.sum_univ_two,x,y] using congrFun h 0
    · simpa [T,step,mulVec,dotProduct,Fin.sum_univ_two,x,y,sub_eq_add_neg] using congrFun h 1
  refine ⟨shift r x,shift r y,?_,?_⟩
  · ext i j
    obtain ⟨t,ht,hx,hy⟩ := localEq j
    simp only [quadratic,shift_mul]
    simp only [Matrix.smul_apply,Matrix.add_apply,shift,of_apply,
      smul_eq_mul, Matrix.zero_apply]
    split
    · apply mul_left_cancel₀ ht
      linear_combination -(a*x j+b*y j) * hx - (c*x j+e*y j) * hy
    · ring
  · have hb : br (shift r x) (shift r y) =
        shift (r*r) (fun j => x (r j)*y j - y (r j)*x j) := by
      rw [br,shift_mul,shift_mul]; ext; simp only [shift,of_apply,Matrix.sub_apply]; split <;> simp
    rw [hb,shift_unit]
    intro i
    obtain ⟨t,_,hx,hy⟩ := localEq i
    intro he
    apply hw i.val
    change a*x i^2+(b+c)*x i*y i+e*y i^2 = 0
    linear_combination y i * hx - x i * hy + t * he

theorem period_iff [NeZero d] (hK : a*e-b*c ≠ 0) (hT : ¬ Scalar (step a b c e)) :
    (∃ A B : Mat K d, quadratic a b c e A B = 0 ∧ IsUnit (br A B)) ↔
      Scalar (step a b c e ^ d) := by
  constructor
  · rintro ⟨A,B,h,u⟩; exact necessary_power hK h u
  exact sufficient_power hK hT

end GC

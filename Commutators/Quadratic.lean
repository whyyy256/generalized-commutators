module

public import Commutators.Binary
public import Mathlib.Tactic.Module
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! A split quadratic over an arbitrary field. The two parameters p,q have
sum c-b and product ae-bc. The proof never divides by 2. -/
@[expose] public noncomputable section
open Matrix
namespace GC
variable {K : Type*} [Field K] {d : ℕ}

def quadratic (a b c e : K) (A B : Mat K d) :=
  a • (A*A) + b • (A*B) + c • (B*A) + e • (B*B)

theorem factor {a b c e : K} (h : a*e = b*c) :
    ∃ x y z w : K, x*z = a ∧ x*w = b ∧ y*z = c ∧ y*w = e := by
  by_cases ha : a = 0
  · subst a
    rw [zero_mul, eq_comm, mul_eq_zero] at h
    rcases h with rfl|rfl
    · exact ⟨0,1,c,e,by simp⟩
    · exact ⟨b,e,0,1,by simp⟩
  exact ⟨1,c/a,a,b,by simp [ha, div_mul_eq_mul_div, mul_comm c, ← h]⟩

theorem products {a b c e p q x y z w : K}
    (hs : p+q = c-b) (ha : x*z=a) (hb : x*w=b+p) (hc : y*z=c-p) (he : y*w=e)
    (A B : Mat K d) :
    (x • A+y • B)*(z • A+w • B) = quadratic a b c e A B + p • br A B ∧
    (z • A+w • B)*(x • A+y • B) = quadratic a b c e A B + q • br A B := by
  have hq : q = c-b-p := by rw [← hs]; ring
  constructor <;> simp only [quadratic, br, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, hq] <;> match_scalars <;>
    first | linear_combination ha | linear_combination hb | linear_combination hc |
      linear_combination he

theorem quadratic_iff {a b c e p q : K} (hs : p+q = c-b) (hp : p*q = a*e-b*c)
    (hne : p ≠ q) (d : ℕ) [NeZero d] :
    (∃ A B : Mat K d, quadratic a b c e A B = 0 ∧ IsUnit (br A B)) ↔ p^d = q^d := by
  have hfac : a*e = (b+p)*(c-p) := by
    linear_combination -hp + p * hs
  obtain ⟨x,y,z,w,ha,hb,hc,he⟩ := factor hfac
  have hΔ : x*w-y*z = p-q := by rw [hb,hc]; linear_combination hs
  have hn := sub_ne_zero.mpr hne
  constructor
  · rintro ⟨A,B,h,u⟩
    obtain ⟨h₁,h₂⟩ := products hs ha hb hc he A B
    have t := det_mul_comm (x • A+y • B) (z • A+w • B)
    rw [h₁,h₂,h,zero_add,zero_add,det_smul,det_smul,Fintype.card_fin] at t
    exact mul_right_cancel₀ ((isUnit_iff_isUnit_det _).mp u).ne_zero t
  intro hd
  have hq : q ≠ 0 := by
    intro e
    rw [e, zero_pow (NeZero.ne d)] at hd
    exact hne ((eq_zero_of_pow_eq_zero hd).trans e.symm)
  have hratio : (p/q)^d = 1 := by rw [div_pow, hd, div_self (pow_ne_zero _ hq)]
  obtain ⟨X,Y,h,u⟩ := (q_iff (p/q) d).mpr
    ⟨fun t => hne ((div_eq_one_iff_eq hq).mp t), orderOf_dvd_iff_pow_eq_one.mpr hratio⟩
  let A := w • X - y • Y
  let B := x • Y - z • X
  have hx : x • A + y • B = (p-q) • X := by rw [← hΔ]; unfold A B; module
  have hy : z • A + w • B = (p-q) • Y := by rw [← hΔ]; unfold A B; module
  obtain ⟨h₁,h₂⟩ := products hs ha hb hc he A B
  rw [hx, hy, smul_mul_assoc, mul_smul_comm] at h₁
  rw [hx, hy, smul_mul_assoc, mul_smul_comm] at h₂
  have hb' : br A B = (p-q) • br X Y := by
    apply smul_right_injective _ hn; dsimp only
    calc
      _ = (quadratic a b c e A B + p • br A B) -
          (quadratic a b c e A B + q • br A B) := by module
      _ = _ := by rw [← h₁, ← h₂, br, smul_sub, smul_sub]
  refine ⟨A,B,?_,by rw [hb', unit_scale _ hn]; exact u⟩
  have hxy : q • (X*Y) = p • (Y*X) := by rw [h, smul_smul, mul_div_cancel₀ _ hq]
  apply smul_right_injective _ hn; dsimp only
  rw [smul_zero]
  calc
    _ = p • (quadratic a b c e A B + q • br A B) -
        q • (quadratic a b c e A B + p • br A B) := by module
    _ = 0 := by
      rw [← h₁, ← h₂, smul_comm q (p-q), smul_comm q (p-q), hxy]
      module

theorem quadratic_conjugator [NeZero d] {a b c e p q : K} (hs : p+q = c-b)
    (hp : p*q = a*e-b*c) (hne : p ≠ q) {A B : Mat K d}
    (h : quadratic a b c e A B = 0) (u : IsUnit (br A B)) :
    ∃ G : Mat K d, IsUnit G ∧ (p/q) ≠ 1 ∧
      G*A = (p/q) • (A*G) ∧ G*B = (p/q) • (B*G) := by
  have hd := (quadratic_iff hs hp hne d).mp ⟨A,B,h,u⟩
  have hq : q ≠ 0 := by
    intro h0
    rw [h0, zero_pow (NeZero.ne d)] at hd
    exact hne ((eq_zero_of_pow_eq_zero hd).trans h0.symm)
  obtain ⟨x,y,z,w,ha,hb,hc,he⟩ := factor (show a*e = (b+p)*(c-p) by
    linear_combination -hp + p * hs)
  have hΔ : x*w-y*z = p-q := by rw [hb,hc]; linear_combination hs
  have hn := sub_ne_zero.mpr hne
  let X := x • A+y • B
  let Y := z • A+w • B
  obtain ⟨h₁,h₂⟩ := products hs ha hb hc he A B
  rw [h,zero_add] at h₁ h₂
  have hxy : X*Y = (p/q) • (Y*X) := by
    unfold X Y; rw [h₁,h₂,smul_smul,div_mul_cancel₀ _ hq]
  have hu : IsUnit (br X Y) := by
    unfold br X Y; rw [h₁,h₂,← sub_smul,unit_scale _ hn]; exact u
  obtain ⟨G,hg,hx,hy⟩ := q_conjugator hxy hu
  have mix (r t : K) (M : Mat K d) (hm : r • X - t • Y = (p-q) • M) :
      G*M = (p/q) • (M*G) := by
    apply smul_right_injective _ hn
    dsimp only
    rw [← mul_smul_comm, smul_comm (p-q), ← smul_mul_assoc, hm.symm,
      mul_sub, mul_smul_comm, mul_smul_comm, hx, hy, sub_mul, smul_mul_assoc, smul_mul_assoc]
    module
  exact ⟨G,hg,(q_factors hxy hu).1,
    mix w y A (by rw [← hΔ]; unfold X Y; module),
    mix (-z) (-x) B (by rw [← hΔ]; unfold X Y; module)⟩

theorem quadratic_traces [IsAlgClosed K] [NeZero (2 : K)] [NeZero d]
    {a b c e : K} (hΔ : (b+c)^2-4*a*e ≠ 0) {A B : Mat K d}
    (h : quadratic a b c e A B = 0) (u : IsUnit (br A B)) :
    trace A = 0 ∧ trace B = 0 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((b+c)^2-4*a*e) zero_lt_two
  have h2 := NeZero.ne (2 : K)
  let p := (c-b+z)/2
  let q := (c-b-z)/2
  have hs : p+q = c-b := by unfold p q; field_simp; ring
  have hp : p*q = a*e-b*c := by
    unfold p q; field_simp; linear_combination -hz
  have hn : p ≠ q := by
    intro he
    have ht : p-q = z := by unfold p q; field_simp; ring
    rw [he,sub_self] at ht
    exact hΔ (by rw [← hz, ← ht]; simp)
  obtain ⟨G,hg,hne,hA,hB⟩ := quadratic_conjugator hs hp hn h u
  exact ⟨trace_of_twist hg hne hA,trace_of_twist hg hne hB⟩

end GC

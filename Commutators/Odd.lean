module

public import Commutators.Period
public import Commutators.Rank
public import Commutators.Small

/-! The odd-size independence statements of Article 1.
The symmetric one holds over any field, even in characteristic two. -/
@[expose] public noncomputable section
open Matrix
namespace GC
variable {K : Type*} [Field K] {d : ℕ} [NeZero d] {A B : Mat K d}
variable {a b c e : K}

theorem even_of_square_zero (h : A * A = 0) (u : IsUnit (br A B)) : Even d := by
  have hx : A ≠ 0 := fun t => u.ne_zero (by simp [br,t])
  have hu : IsUnit (alt K 2 ![A,B]) := by rw [alt_two]; exact u
  have hr := rank_span ![A,B] hu (X := A) (Submodule.subset_span ⟨0,rfl⟩) hx
  have he := rank_add_rank_le_card_of_mul_eq_zero h
  rw [Fintype.card_fin] at he
  exact ⟨A.rank,by norm_num at hr; omega⟩

private theorem symmetric_singular (u : IsUnit (br A B)) (hd : Odd d)
    (h : quadratic a b b e A B = 0) (hs : a*e-b*b = 0) :
    a = 0 ∧ b = 0 ∧ e = 0 := by
  have hodd := Nat.not_even_iff_odd.mpr hd
  by_cases ha : a = 0
  · subst a
    have hb : b = 0 := by simpa using hs
    subst b
    refine ⟨rfl,rfl,?_⟩
    by_contra he
    have hB : B * B = 0 := by
      apply smul_right_injective _ he
      simpa [quadratic] using h
    exact hodd (even_of_square_zero hB (B := A)
      (by rw [show br B A = -br A B by unfold br; abel]; exact u.neg))
  exfalso
  let X := a • A + b • B
  have hX : X * X = 0 := by
    calc
      _ = a • quadratic a b b e A B := by
        simp only [X,quadratic,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
        match_scalars <;> first | linear_combination -hs | ring
      _ = 0 := by rw [h,smul_zero]
  have hb : br X B = a • br A B := by
    simp only [X,br,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]; module
  exact hodd (even_of_square_zero hX (B := B) (by rw [hb,unit_scale _ ha]; exact u))

theorem symmetric_odd (u : IsUnit (br A B)) (hd : Odd d)
    (h : quadratic a b b e A B = 0) : a = 0 ∧ b = 0 ∧ e = 0 := by
  by_cases hs : a*e-b*b = 0
  · exact symmetric_singular u hd h hs
  obtain ⟨r,hr⟩ := necessary_power hs h u
  obtain ⟨k,hk⟩ := hd
  let z := b*b-a*e
  have hz : z^k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (sub_ne_zero.mp hs).symm)
  have h2 : step a b b e ^ 2 = z • (1 : Mat K 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [step,z,pow_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  rw [hk,pow_succ,pow_mul,h2,smul_pow,one_pow,smul_mul_assoc,one_mul] at hr
  have ha : a = 0 := by
    have t := congrArg (fun M => M 1 0) hr
    simpa [step,Matrix.one_apply,hz] using t
  have he : e = 0 := by
    have t := congrArg (fun M => M 0 1) hr
    simpa [step,Matrix.one_apply,hz] using t
  have hb : b = -b := by
    apply mul_left_cancel₀ hz
    have t := congrArg (fun M => M 0 0) hr
    have t' := congrArg (fun M => M 1 1) hr
    simp [step] at t t'
    rw [mul_neg]; exact t.trans t'.symm
  refine ⟨ha,?_,he⟩
  have t : b • br A B = 0 := by
    rw [br,smul_sub,sub_eq_add_neg,← neg_smul,← hb]
    simpa [quadratic,ha,he] using h
  exact (smul_eq_zero.mp t).resolve_right u.ne_zero

theorem symmetric_independent (u : IsUnit (br A B)) (hd : Odd d) :
    LinearIndependent K ![A^2,A*B+B*A,B^2] := by
  apply Fintype.linearIndependent_iff.mpr
  intro f h i
  have e : quadratic (f 0) (f 1) (f 1) (f 2) A B = 0 := by
    simpa [quadratic,Fin.sum_univ_succ,pow_two,smul_add,add_assoc] using h
  obtain ⟨ha,hb,hc⟩ := symmetric_odd u hd e
  fin_cases i <;> assumption

theorem quadratic_independent [IsAlgClosed K] [CharZero K] (u : IsUnit (br A B))
    (hd : Odd d) (ht : ¬ (trace A = 0 ∧ trace B = 0)) :
    LinearIndependent K ![A^2,A*B,B*A,B^2] := by
  suffices ∀ a b c e : K, quadratic a b c e A B = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 by
    apply Fintype.linearIndependent_iff.mpr
    intro f h i
    obtain ⟨ha,hb,hc,he⟩ := this (f 0) (f 1) (f 2) (f 3)
      (by simpa [quadratic,Fin.sum_univ_succ,pow_two,add_assoc] using h)
    fin_cases i <;> assumption
  intro a b c e h
  by_cases hΔ : (b+c)^2-4*a*e = 0
  · by_cases he : c = b
    · subst c
      obtain ⟨h₁,h₂,h₃⟩ := symmetric_odd u hd h
      exact ⟨h₁,h₂,h₂,h₃⟩
    let p := (c-b)/2
    have hs : p+p = c-b := by unfold p; ring
    have hp : p*p = a*e-b*c := by unfold p; linear_combination hΔ/4
    have hn : p ≠ 0 := div_ne_zero (sub_ne_zero.mpr he) (by norm_num)
    exact False.elim ((Nat.cast_ne_zero.mpr (NeZero.ne d)) (repeated_size hs hp hn h u))
  exact False.elim (ht (quadratic_traces hΔ h u))

end GC

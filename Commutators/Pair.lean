module

public import Commutators.Small

/-! Pulling out a commuting letter, then a pair commuting with all remaining
letters. Both identities hold without dividing by any scalar. -/
@[expose] public noncomputable section
open Equiv Matrix
namespace GC
variable {K R : Type*} [Field K] [Ring R] [Algebra K R] {n : ℕ}

abbrev front (X : R) (A : Fin n → R) : Fin (n+1) → R := Fin.cons X A

omit [Ring R] in
private theorem rest_front (X : R) (A : Fin (n+1) → R) (i : Fin (n+1)) :
    rest (front X A) i.succ = front X (rest A i) ∘ swap 0 i := by
  funext j
  by_cases h : j = i
  · subst j; simp [rest,front]
  by_cases hj : j = 0
  · subst j
    cases i using Fin.cases with
    | zero => contradiction
    | succ k =>
      have e : (1 : Fin (n+2)) ≠ k.succ.succ :=
        fun he => h (Fin.succ_injective _ he)
      simp [rest,front,swap_apply_def,e]
  obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
  simp [rest,front,swap_apply_def,h]

/-- Expansion separating out the first letter, with a consistent ordering
on all the smaller tuples. -/
theorem split_front (X : R) (A : Fin (n+1) → R) :
    alt K (n+2) (front X A) = X * alt K (n+1) A -
      ∑ i, A i * ((if i = 0 then (1 : ℤˣ) else -1) •
        alt K (n+1) (front X (rest A i))) := by
  rw [left_expansion, Fin.sum_univ_succ]
  have h : rest (front X A) 0 = A := by ext; simp [rest,front]
  simp only [cof, h, ite_true, one_smul, rest_front, AlternatingMap.map_perm,
    Perm.sign_swap', Fin.succ_ne_zero, ite_false, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : i = 0 <;> simp [front, Units.smul_def,e,eq_comm]

theorem central_front (X : R) (A : Fin n → R) (h : ∀ i, Commute X (A i)) :
    alt K (n+1) (front X A) = if n % 2 = 0 then X * alt K n A else 0 := by
  induction n with
  | zero => simp [alt_one,alt_zero,front]
  | succ n ih =>
    rw [split_front]
    have t (i) := ih (rest A i) (fun j => h _)
    by_cases hn : n%2 = 0
    · have hn' : (n+1)%2 ≠ 0 := by omega
      simp only [t,hn,ite_true,hn',ite_false,sub_eq_zero]
      rw [left_expansion A, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc,(h i).eq,mul_assoc,cof]
      simp only [Units.smul_def,mul_smul_comm]
    · have hn' : (n+1)%2 = 0 := by omega
      simp [t,hn,hn']

theorem pair_front (X Y : R) (A : Fin n → R)
    (hx : ∀ i, Commute X (A i)) (hy : ∀ i, Commute Y (A i)) :
    alt K (n+2) (front X (front Y A)) =
      (n/2+1) • (br X Y * alt K n A) := by
  induction n with
  | zero =>
    simp [alt_two, alt_zero, front]
  | succ n ih =>
    rw [split_front,Fin.sum_univ_succ]
    have h : rest (front Y A) 0 = A := by ext; simp [rest,front]
    have hs (i : Fin (n+1)) :
        front X (rest (front Y A) i.succ) =
          front X (front Y (rest A i)) ∘ swap (0 : Fin (n+1)).succ i.succ := by
      rw [rest_front]
      funext j
      cases j using Fin.cases with
      | zero => simp only [Function.comp_apply,swap_apply_def,Ne.symm (Fin.succ_ne_zero _),
          ite_false,front,Fin.cons_zero]
      | succ j =>
        have e : swap (0 : Fin (n+1)).succ i.succ j.succ = (swap 0 i j).succ := by
          simp only [swap_apply_def, Fin.succ_inj]
          split_ifs <;> rfl
        simp only [Function.comp_apply, e, front, Fin.cons_succ]
    have t (i) := ih (rest A i) (fun j => hx _) (fun j => hy _)
    simp only [hs, AlternatingMap.map_perm, h, ite_true, one_smul, Fin.succ_ne_zero,
      ite_false, central_front Y A hy, central_front X A hx]
    have sum : (∑ i, front Y A i.succ *
        ((-1 : ℤˣ) • Perm.sign (swap (0 : Fin (n+1)).succ i.succ) •
          alt K (n+2) (front X (front Y (rest A i))))) =
        -((n/2+1) • (br X Y * alt K (n+1) A)) := by
      rw [left_expansion A, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : Commute (br X Y) (A i) :=
        ((hx i).mul_left (hy i)).sub_left ((hy i).mul_left (hx i))
      rw [t, Perm.sign_swap', ← mul_assoc (br X Y), hc.eq, mul_assoc]
      simp only [Fin.succ_inj, front, Fin.cons_succ, cof, eq_comm (a := i)]
      by_cases hi : 0 = i <;>
        simp only [hi, ite_true, ite_false, Units.smul_def, Units.val_neg, Units.val_one,
          neg_smul, one_smul, neg_neg, mul_neg, smul_neg, mul_smul_comm]
    rw [sum]
    change _ - (Y * _ + _) = _
    by_cases hn : (n+1)%2 = 0
    · rw [ite_eq_left hn,ite_eq_left hn, show (n+1)/2+1 = (n/2+1)+1 by omega, add_smul (n/2+1) 1,
        one_smul, br, sub_mul, mul_assoc, mul_assoc]
      abel
    · rw [ite_eq_right hn,ite_eq_right hn, show (n+1)/2+1 = n/2+1 by omega]
      simp

end GC

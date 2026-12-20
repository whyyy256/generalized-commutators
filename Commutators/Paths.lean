module

public import Commutators.Grading
public import Commutators.Small

/-! Row-by-row certificates for tuples of partial permutation matrices.
The recursion is proved equal to the alternating polynomial before evaluation. -/
@[expose] public noncomputable section
open Matrix
namespace GC.Paths
variable {d n : ℕ} {K : Type*} [Field K]

abbrev Row (d : ℕ) := Fin d → Option (Fin d)

def mat (K : Type*) [Field K] (r : Row d) : Mat K d :=
  Matrix.of fun i j => if r i = some j then 1 else 0

theorem step (r : Row d) (X : Mat K d) (i j) :
    (mat K r * X) i j = (r i).elim 0 (fun k => X k j) := by
  cases e : r i <;> simp [mat,Matrix.mul_apply,e,ite_mul]

def total : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => f 0 + total n (fun k => f k.succ)

theorem total_eq (n : ℕ) (f : Fin n → ℤ) : total n f = ∑ k, f k := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Fin.sum_univ_succ]

def signed : {n : ℕ} → (Fin n → Row d) → Fin d → Fin d → ℤ
  | 0, _, i, j => if i = j then 1 else 0
  | n+1, A, i, j => total (n+1) fun k =>
      (A k i).elim 0 fun u =>
        let v := signed (rest A k) u j
        if k = 0 then v else -v

theorem signed_eq (K : Type*) [Field K] (A : Fin n → Row d) (i j) :
    (alt K n (mat K ∘ A)) i j = (signed A i j : K) := by
  induction n generalizing i with
  | zero => simp [signed,alt_zero,Matrix.one_apply]
  | succ n ih =>
    rw [left_expansion,Matrix.sum_apply,signed,total_eq,Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Function.comp_apply,step]
    cases e : A k i with
    | none => simp
    | some u =>
      have h : rest (mat K ∘ A) k = mat K ∘ rest A k := rfl
      simp only [cof,h,Option.elim_some]
      by_cases hk : k = 0 <;> simp [hk,ih,Units.smul_def]

def walk : {n : ℕ} → (Fin n → Row d) → Row d
  | 0, _ => some
  | _+1, A => fun i => (A 0 i).bind (walk (fun k => A k.succ))

theorem walk_eq (K : Type*) [Field K] (A : Fin n → Row d) :
    word (mat K ∘ A) = mat K (walk A) := by
  induction n with
  | zero => ext i j; simp [word,mat,walk,Matrix.one_apply]
  | succ n ih =>
    rw [word_cons]
    change mat K (A 0) * word (mat K ∘ (fun k : Fin n => A k.succ)) = _
    rw [ih]
    ext i j
    rw [step]
    cases e : A 0 i <;> simp [mat,walk,e]

end GC.Paths

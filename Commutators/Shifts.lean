module

public import Commutators.Trace

/-! Weighted permutations. A single shift need not be a full cycle.
The column at j first sees the rightmost factor of a word. -/
@[expose] public noncomputable section
open Equiv Matrix
namespace GC
variable {K : Type*} [Field K] {d l m s : ℕ}

def shift (r : Perm (Fin d)) (w : Fin d → K) : Mat K d :=
  of fun i j => if i = r j then w j else 0

theorem shift_mul (r t : Perm (Fin d)) (w v : Fin d → K) :
    shift r w * shift t v = shift (r*t) (fun j => w (t j) * v j) := by
  ext i j
  simp [Matrix.mul_apply, shift, mul_ite, ite_mul]
  rfl

theorem shift_unit (r : Perm (Fin d)) (w : Fin d → K) :
    IsUnit (shift r w) ↔ ∀ j, w j ≠ 0 := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_apply,
    Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
  · rcases Int.units_eq_one_or (Perm.sign r) with e|e <;>
      simp [e, Units.smul_def, shift, Finset.prod_ne_zero_iff]
  intro σ _ h
  obtain ⟨j,hj⟩ : ∃ j, σ j ≠ r j := by
    by_contra! h'; exact h (Equiv.ext h')
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [shift, hj]), smul_zero]

theorem shift_zero (r : Perm (Fin d)) (w : Fin d → K) :
    shift r w = 0 ↔ ∀ j, w j = 0 := by
  constructor
  · intro h j; simpa [shift] using congrArg (fun M : Mat K d => M (r j) j) h
  · intro h; ext; simp [shift, h]

theorem word_shift (r : Perm (Fin d)) (B : Fin m → Fin d → K) :
    word (fun i => shift r (B i)) =
      shift (r^m) (fun j => ∏ i, B i ((r ^ i.rev.val) j)) := by
  induction m with
  | zero => ext; simp [word, shift, Matrix.one_apply]
  | succ n ih =>
    rw [word_cons, ih (fun i => B i.succ), shift_mul, pow_succ']
    congr 1
    funext j
    rw [Fin.prod_univ_succ]
    simp [Fin.val_rev, Nat.succ_sub_succ_eq_sub]

def inputs (r : Perm (Fin d)) (v : Fin d → Fin l → K) (i : Fin l) :=
  shift r (fun j => v j i)

def window (r : Perm (Fin d)) (v : Fin d → Fin l → K) (j : Fin d) : Mat K l :=
  of fun k i => v ((r ^ i.rev.val) j) k

def evaluate (r : Perm (Fin d)) (v : Fin d → Fin l → K)
    (c : (Fin m → Fin l) → K) (j : Fin d) :=
  ∑ w, c w * ∏ i, v ((r ^ i.rev.val) j) (w i)

theorem form_shift (r : Perm (Fin d)) (v : Fin d → Fin l → K)
    (c : (Fin m → Fin l) → K) :
    form (inputs r v) c = shift (r^m) (evaluate r v c) := by
  have e (w : Fin m → Fin l) :
      word (inputs r v ∘ w) = shift (r^m) (fun j => ∏ i, v ((r ^ i.rev.val) j) (w i)) :=
    word_shift r (fun i j => v j (w i))
  ext a b
  by_cases h : a = (r ^ m) b <;>
    simp [form, Matrix.sum_apply, e, shift, h, evaluate]

theorem alt_shift (r : Perm (Fin d)) (v : Fin d → Fin l → K) :
    alt K l (inputs r v) = shift (r^l) (fun j => (window r v j).det) := by
  have e (σ : Perm (Fin l)) :
      word (inputs r v ∘ σ) = shift (r^l) (fun j => ∏ i, v ((r ^ i.rev.val) j) (σ i)) :=
    word_shift r (fun i j => v j (σ i))
  ext a b
  by_cases h : a = (r ^ l) b <;>
    simp [expansion, Matrix.sum_apply, e, shift, h, window, det_apply]

/-- Exact criterion for arbitrary numbers of variables, relations and degree. -/
theorem solution_shift_iff (r : Perm (Fin d)) (v : Fin d → Fin l → K)
    (c : Fin s → (Fin m → Fin l) → K) :
    Solution c (inputs r v) ↔
    (∀ j, (window r v j).det ≠ 0) ∧ ∀ i j, evaluate r v (c i) j = 0 := by
  simp only [Solution, alt_shift, shift_unit, form_shift, shift_zero]

end GC

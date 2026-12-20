module

public import Mathlib.Data.List.Rotate
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.IntervalCases

/-! A certificate for the integer part of Article 09. No assumption about
generic smoothness is built into this finite calculation. -/
@[expose] public noncomputable section
namespace GC.Blocks

def next : List ℕ → List (List ℕ)
  | [] => [[1]]
  | b :: t => [1 :: b :: t, (b+1) :: t]

def rows : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (rows n).flatMap next

theorem exhaustive {a : List ℕ} (hp : ∀ b ∈ a, 0 < b) : a ∈ rows a.sum := by
  suffices ∀ n (b : List ℕ), b.sum = n → (∀ x ∈ b, 0 < x) → b ∈ rows n from
    this _ _ rfl hp
  intro n
  induction n with
  | zero =>
    rintro (_|⟨b,t⟩) h s
    · simp [rows]
    have := s b (by simp)
    rw [List.sum_cons] at h
    omega
  | succ n ih =>
    rintro (_|⟨b,t⟩) h s
    · simp at h
    rw [List.sum_cons] at h
    rw [rows, List.mem_flatMap]
    have hb := s b (by simp)
    have ht : ∀ x ∈ t, 0 < x := fun x hx => s x (by simp [hx])
    cases b with
    | zero => omega
    | succ b =>
      by_cases h0 : b = 0
      · subst b
        refine ⟨t, ih t (by omega) ht, ?_⟩
        cases t <;> simp [next]
      · refine ⟨b::t, ih _ (by rw [List.sum_cons]; omega) ?_, by simp [next]⟩
        simpa using And.intro (Nat.pos_of_ne_zero h0) ht

def h (a : List ℕ) (j : ℕ) := (List.zipWith (· * ·) a (a.rotate j)).sum

theorem periodic (a : List ℕ) (l : ℕ) (hl : a.rotate l = a) (m : ℕ) :
    h a m = h a (m % l) := by
  have e (k : ℕ) : a.rotate (l*k) = a := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, hl]
  unfold h
  have f : a.rotate (m % l) = a.rotate m := by
    calc
      _ = (a.rotate (l * (m / l))).rotate (m % l) := by rw [e]
      _ = _ := by rw [List.rotate_rotate, Nat.add_comm, Nat.mod_add_div]
  rw [f]

def cap (e j : ℕ) := if e = 10 ∧ 2 ≤ j ∧ j ≤ 4 then 6 else 5

def candidates (e : ℕ) := (rows e).filter (fun a => a.rotate 6 == a)

def passes (e : ℕ) : Bool :=
  (candidates e).all fun a => (List.range 6).all fun j =>
    decide (6 * h a 1 < h a 0 + (cap e j + 1) * h a j)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem table :
    [4,5,6,7,8,9,10].map (fun e => (candidates e).length) = [8,12,19,29,54,94,178] ∧
    [4,5,6,7,8,9,10].all passes = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
theorem distinct :
    ∀ e ∈ [4,5,6,7,8,9,10], (candidates e).Nodup ∧
      ∀ a ∈ candidates e, a.sum = e ∧ ∀ b ∈ a, 0 < b := by
  decide +kernel

theorem bound (a : List ℕ) (m s : ℕ) (hp : ∀ b ∈ a, 0 < b)
    (h₁ : 4 ≤ a.sum) (h₂ : a.sum ≤ 10) (hc : a.rotate 6 = a)
    (budget : h a 0 + s * h a m ≤ 6 * h a 1) : s ≤ cap a.sum (m % 6) := by
  have hm : a.sum ∈ [4,5,6,7,8,9,10] := by simp; omega
  have ht := List.all_eq_true.mp table.2 a.sum hm
  have ha : a ∈ candidates a.sum := List.mem_filter.mpr ⟨exhaustive hp, by simp [hc]⟩
  have hb := List.all_eq_true.mp (List.all_eq_true.mp ht a ha) (m%6)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hx := of_decide_eq_true hb
  rw [periodic a 6 hc m] at budget
  by_contra! hn
  exact (Nat.not_lt_of_ge ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hn) _).trans budget)) hx

theorem witness (m : ℕ) (hm : 2 ≤ m%6 ∧ m%6 ≤ 4) :
    let a := [3,3,1,1,1,1]
    h a 0 + 6 * h a m ≤ 6 * h a 1 := by
  dsimp only
  rw [periodic _ 6 (by decide) m]
  generalize m%6 = j at *
  obtain ⟨h₁,h₂⟩ := hm
  interval_cases j <;> decide

end GC.Blocks

module

public import Commutators.Trace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Exact word spaces. Equality of two successive dimensions a distance l
apart is permanent. No irreducibility or genericity is assumed. -/
@[expose] public noncomputable section
open Matrix Module
namespace GC
variable {K : Type*} [Field K] {d l m : ℕ}

def words (A : Fin l → Mat K d) (m : ℕ) :=
  Submodule.span K (Set.range (fun w : Fin m → Fin l => word (A ∘ w)))

theorem alt_mem (A : Fin l → Mat K d) : alt K l A ∈ words A l := by
  rw [expansion]
  apply Submodule.sum_mem
  intro σ _
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
  exact (words A l).smul_mem _ (Submodule.subset_span ⟨σ,rfl⟩)

theorem form_mem (A : Fin l → Mat K d) (c : (Fin m → Fin l) → K) :
    form A c ∈ words A m := by
  exact Submodule.sum_mem _ fun w _ => (words A m).smul_mem _ (Submodule.subset_span ⟨w,rfl⟩)

theorem prepend (A : Fin l → Mat K d) (i : Fin l) {X : Mat K d} (hx : X ∈ words A m) :
    A i * X ∈ words A (m+1) := by
  unfold words at hx
  induction hx using Submodule.span_induction with
  | mem X h =>
    obtain ⟨w,rfl⟩ := h
    apply Submodule.subset_span
    refine ⟨Fin.cons i w,?_⟩
    dsimp only
    rw [word_cons]
    simp [Function.comp_def]
  | zero => simp
  | add X Y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r X _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

theorem extend_words (A : Fin l → Mat K d) (m : ℕ) :
    (words A m).map (LinearMap.mulRight K (alt K l A)) ≤ words A (m+l) := by
  induction m with
  | zero =>
    rw [Nat.zero_add, words, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    simpa [word] using alt_mem A
  | succ m ih =>
    rw [words,Submodule.map_span, Nat.succ_add]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
    change word (A ∘ w) * _ ∈ _
    rw [word_cons,mul_assoc]
    apply prepend A
    exact ih ⟨_,Submodule.subset_span ⟨(fun i => w i.succ),rfl⟩,rfl⟩

def Stable (A : Fin l → Mat K d) (m : ℕ) :=
  (words A m).map (LinearMap.mulRight K (alt K l A)) = words A (m+l)

theorem stable_succ (A : Fin l → Mat K d) (h : Stable A m) : Stable A (m+1) := by
  refine le_antisymm (extend_words A _) ?_
  rw [Nat.succ_add]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  dsimp only
  have t : word (A ∘ (fun i : Fin (m+l) => w i.succ)) ∈ words A (m+l) :=
    Submodule.subset_span ⟨_,rfl⟩
  unfold Stable at h
  rw [← h] at t
  obtain ⟨Y,hY,e⟩ := t
  refine ⟨_,prepend A (w 0) hY,?_⟩
  rw [word_cons,LinearMap.mulRight_apply,mul_assoc]
  exact congrArg (A (w 0) * ·) e

theorem stable_after (A : Fin l → Mat K d) (h : Stable A m) {t : ℕ} (ht : m ≤ t) :
    Stable A t := by
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact stable_succ A ih

theorem dim_map (A : Fin l → Mat K d) (hu : IsUnit (alt K l A)) (m : ℕ) :
    finrank K ((words A m).map (LinearMap.mulRight K (alt K l A))) =
    finrank K (words A m) := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  exact fun _ _ h => Subtype.ext (hu.mul_right_cancel h)

theorem cutoff [NeZero d] (A : Fin l → Mat K d) (hu : IsUnit (alt K l A))
    (b : ℕ) (upper : ∀ k, finrank K (words A (l*k)) ≤ b)
    (hm : l*(b-1) ≤ m) : Stable A m := by
  by_contra hn
  have growth (k : ℕ) (hk : k ≤ b) : k+1 ≤ finrank K (words A (l*k)) := by
    induction k with
    | zero =>
      rw [Nat.mul_zero]
      apply Submodule.one_le_finrank_iff.mpr
      intro h
      have t : (1 : Mat K d) ∈ words A 0 :=
        Submodule.subset_span ⟨Fin.elim0,by simp [word]⟩
      rw [h,Submodule.mem_bot] at t
      exact one_ne_zero t
    | succ k ih =>
      have ne : ¬ Stable A (l*k) := fun e => hn (stable_after A e
        ((Nat.mul_le_mul_left l (show k ≤ b-1 by omega)).trans hm))
      have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (extend_words A (l*k)) ne)
      rw [dim_map A hu] at lt
      rw [Nat.mul_succ]
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt lt)
  exact (Nat.not_succ_le_self b) ((growth b le_rfl).trans (upper b))

theorem eventual_period [NeZero d] (A : Fin l → Mat K d) (hu : IsUnit (alt K l A))
    (hm : l*(d^2-1) ≤ m) :
    finrank K (words A (m+l)) = finrank K (words A m) := by
  have h := cutoff A hu (d^2) (fun k =>
    (words A (l*k)).finrank_le.trans (by simp [Mat,finrank_matrix,sq])) hm
  unfold Stable at h
  rw [← h, dim_map A hu]

end GC

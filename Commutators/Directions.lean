module

public import Commutators.Classification

/-! Dimension statements for the span of all ordinary commutators. -/
@[expose] public noncomputable section
open Module
namespace GC
variable {K : Type*} [Field K] {n d : ℕ}

def brackets (A : Fin n → Mat K d) :=
  Submodule.span K (Set.range fun ij : Fin n × Fin n => br (A ij.1) (A ij.2))

theorem bracket_mem (A : Fin n → Mat K d) (i j : Fin n) :
    br (A i) (A j) ∈ brackets A := Submodule.subset_span ⟨(i,j),rfl⟩

theorem brackets_pos [NeZero d] (hn : 2 ≤ n) (A : Fin n → Mat K d)
    (hu : IsUnit (alt K n A)) : 1 ≤ finrank K (brackets A) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hk
  subst n
  obtain ⟨σ,h⟩ := leading_pair A hu
  apply Submodule.one_le_finrank_iff.mpr
  intro he
  apply h
  have hm := bracket_mem A (σ 0) (σ (0 : Fin (k+1)).succ)
  simpa [he] using hm

theorem brackets_le_one (A : Fin n → Mat K d) :
    finrank K (brackets A) ≤ 1 ↔ ∃ Z, OnLine A Z := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := finrank_le_one_iff.mp h
    refine ⟨z.val,fun i j => ?_⟩
    obtain ⟨c,hc⟩ := hz ⟨_,bracket_mem A i j⟩
    exact ⟨c,congrArg Subtype.val hc.symm⟩
  rintro ⟨Z,h⟩
  have le : brackets A ≤ Submodule.span K (Set.range (fun _ : Fin 1 => Z)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    obtain ⟨c,hc⟩ := h i j
    change br (A i) (A j) ∈ _
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩)
  exact (Submodule.finrank_mono le).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))

theorem brackets_two [CharZero K] [NeZero d] (hn : 4 ≤ n) (A : Fin n → Mat K d)
    (hu : IsUnit (alt K n A)) : 2 ≤ finrank K (brackets A) := by
  by_contra! h
  obtain ⟨Z,hZ⟩ := (brackets_le_one A).mp (by omega)
  exact line_singular hn A Z hZ hu

theorem brackets_upper (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ∃ A : Fin n → Mat K (2^(n/2)), IsUnit (alt K n A) ∧ finrank K (brackets A) ≤ n/2 := by
  obtain ⟨A,Z,u,h⟩ := few_brackets K n
  have le : brackets A ≤ Submodule.span K (Set.range Z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change br (A i) (A j) ∈ _
    rcases h i j with he|⟨k,he|he⟩ <;> rw [he]
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨k,rfl⟩
    · exact Submodule.neg_mem _ (Submodule.subset_span ⟨k,rfl⟩)
  exact ⟨A,u,(Submodule.finrank_mono le).trans
    ((finrank_range_le_card Z).trans_eq (Fintype.card_fin _))⟩

theorem brackets_one_iff (K : Type*) [Field K] (p : ℕ) [CharP K p] [NeZero p]
    (n d : ℕ) [NeZero d] (hn : 4 ≤ n) :
    (∃ A : Fin n → Mat K d, IsUnit (alt K n A) ∧ finrank K (brackets A) = 1) ↔
      n/2 < p ∧ p^(n/2) ∣ d := by
  rw [← line_iff K p n d hn]
  constructor
  · rintro ⟨A,u,h⟩
    obtain ⟨Z,hZ⟩ := (brackets_le_one A).mp h.le
    exact ⟨A,Z,u,hZ⟩
  rintro ⟨A,Z,u,hZ⟩
  exact ⟨A,u,le_antisymm ((brackets_le_one A).mpr ⟨Z,hZ⟩) (brackets_pos (by omega) A u)⟩

/-- The minimum is taken across all positive matrix sizes. -/
theorem minimum_small (K : Type*) [Field K] [CharZero K] (n : ℕ) (h₂ : 2 ≤ n) (h₅ : n ≤ 5) :
    IsLeast {b : ℕ | ∃ (d : ℕ) (_ : NeZero d) (A : Fin n → Mat K d),
      IsUnit (alt K n A) ∧ finrank K (brackets A) = b} (n/2) := by
  have lower {d : ℕ} [NeZero d] (A : Fin n → Mat K d) (u : IsUnit (alt K n A)) :
      n/2 ≤ finrank K (brackets A) := by
    by_cases h : 4 ≤ n
    · exact le_trans (by omega) (brackets_two h A u)
    exact le_trans (by omega) (brackets_pos h₂ A u)
  constructor
  · obtain ⟨A,u,h⟩ := brackets_upper K n
    exact ⟨_,inferInstance,A,u,le_antisymm h (lower A u)⟩
  rintro _ ⟨d,hd,A,u,rfl⟩
  exact lower A u

end GC

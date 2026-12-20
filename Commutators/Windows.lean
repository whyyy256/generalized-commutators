module

public import Commutators.Shifts
public import Mathlib.Algebra.Polynomial.Roots

/-! Article 08: the explicit obstructing system. A point is encoded by a
nonzero polynomial of degree below l; evaluation at t is the linear form
with coefficient vector (1,t,...,t^(l-1)). -/
@[expose] public noncomputable section
open Polynomial
namespace GC
variable {K : Type*} [Field K] {l m s N : ℕ}

def slot (j : Fin (N+1-m)) (k : Fin m) : Fin N :=
  ⟨j.val+k.val, by omega⟩

/-- Count zeroes with multiplicity in the *position* in the list,
not in the set of distinct projective points. -/
theorem window_bound (t : Fin s × Fin m ↪ K) (v : Fin N → K[X])
    (hn : ∀ i, v i ≠ 0) (hd : ∀ i, (v i).natDegree < l)
    (h : ∀ a j, ∏ k : Fin m, (v (slot (N:=N) j k)).eval (t (a,k)) = 0) :
    s * (N+1-m) ≤ (l-1)*N := by
  classical
  let Z := fun i => (v i).roots.toFinset
  have hZ (i) : (Z i).card ≤ l-1 :=
    ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans (by have := hd i; omega)
  have ex (a : Fin s) (j : Fin (N+1-m)) : ∃ k : Fin m, t (a,k) ∈ Z (slot j k) := by
    obtain ⟨k,_,hk⟩ := Finset.prod_eq_zero_iff.mp (h a j)
    exact ⟨k,Multiset.mem_toFinset.mpr ((mem_roots (hn _)).mpr hk)⟩
  choose f hf using ex
  let g : Fin s × Fin (N+1-m) → Σ i, ↥(Z i) := fun z =>
    ⟨slot z.2 (f z.1 z.2), t (z.1, f z.1 z.2), hf _ _⟩
  have hi : Function.Injective g := by
    rintro ⟨a,j⟩ ⟨b,k⟩ e
    have e₁ : j.val + (f a j).val = k.val + (f b k).val := congrArg (fun z => z.1.val) e
    have e₂ : t (a,f a j) = t (b,f b k) := congrArg (fun z => z.2.val) e
    obtain ⟨rfl,ef⟩ := Prod.mk.inj (t.injective e₂)
    rw [ef] at e₁
    exact Prod.ext rfl (Fin.ext (Nat.add_right_cancel e₁))
  have hc := Fintype.card_le_of_injective g hi
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma,Fintype.card_coe] at hc
  refine hc.trans ?_
  simpa [Nat.mul_comm] using Finset.sum_le_card_nsmul Finset.univ
    (fun i => (Z i).card) (l-1) (fun i _ => hZ i)

theorem obstructed [Infinite K] (l m s N : ℕ) (h : (l-1)*N < s*(N+1-m)) :
    ∃ t : Fin s × Fin m ↪ K, ¬ ∃ v : Fin N → K[X],
      (∀ i, v i ≠ 0) ∧ (∀ i, (v i).natDegree < l) ∧
      ∀ a j, ∏ k : Fin m, (v (slot (N:=N) j k)).eval (t (a,k)) = 0 := by
  let t := (Fintype.equivFin (Fin s × Fin m)).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding K))
  refine ⟨t, ?_⟩
  rintro ⟨v,hn,hd,hv⟩
  exact (Nat.not_le.mpr h) (window_bound t v hn hd hv)

end GC

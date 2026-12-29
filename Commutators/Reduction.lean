module

public import Commutators.Pair
public import Commutators.Weyl
public import Mathlib.Tactic.Module

/-! Elimination for tuples whose ordinary brackets lie on one line. -/
@[expose] public noncomputable section
open Matrix Equiv
namespace GC
variable {K : Type*} [Field K] {d n : ℕ}

def OnLine (A : Fin n → Mat K d) (Z : Mat K d) : Prop :=
  ∀ i j, ∃ c : K, br (A i) (A j) = c • Z

private theorem extend_line {A : Fin n → Mat K d} {Z : Mat K d} (h : OnLine A Z)
    {X Y : Mat K d} (hx : X ∈ Submodule.span K (Set.range A))
    (hy : Y ∈ Submodule.span K (Set.range A)) : ∃ c : K, br X Y = c • Z := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem X Y hs ht =>
    obtain ⟨i,rfl⟩ := hs
    obtain ⟨j,rfl⟩ := ht
    exact h i j
  | zero_left | zero_right => exact ⟨0, by simp [br]⟩
  | add_left x y z _ _ _ h₁ h₂ =>
    obtain ⟨r,hr⟩ := h₁; obtain ⟨s,hs⟩ := h₂
    exact ⟨r+s, by rw [add_smul, ← hr, ← hs]; unfold br; noncomm_ring⟩
  | add_right x y z _ _ _ h₁ h₂ =>
    obtain ⟨r,hr⟩ := h₁; obtain ⟨s,hs⟩ := h₂
    exact ⟨r+s, by rw [add_smul, ← hr, ← hs]; unfold br; noncomm_ring⟩
  | smul_left r _ _ _ _ h | smul_right r _ _ _ _ h =>
    obtain ⟨s,hs⟩ := h
    exact ⟨r*s, by rw [← smul_smul, ← hs]; unfold br; rw [smul_mul_assoc,mul_smul_comm,smul_sub]⟩

private theorem shear (X Y : Mat K d) (B : Fin n → Mat K d) (u v : Fin n → K) :
    alt K (n+2) (front X (front Y (fun i => B i + v i • X - u i • Y))) =
    alt K (n+2) (front X (front Y B)) := by
  let f (S : Finset (Fin n)) := front X (front Y
    (fun i => if i ∈ S then B i + v i • X - u i • Y else B i))
  suffices ∀ S, alt K (n+2) (f S) = alt K (n+2) (f ∅) by
    simpa [f] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert i S hi ih =>
    let j := i.succ.succ
    have e : f (insert i S) = Function.update (f S) j
        (f S j + v i • f S 0 + (-u i) • f S (0 : Fin (n+1)).succ) := by
      funext k
      cases k using Fin.cases with
      | zero => rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]; rfl
      | succ k =>
        cases k using Fin.cases with
        | zero =>
          rw [Function.update_of_ne (fun e => (Fin.succ_ne_zero i).symm (Fin.succ_injective _ e))]
          rfl
        | succ k =>
          by_cases hk : k = i
          · subst k; rw [Function.update_self]; simp [f,j,front,hi,sub_eq_add_neg]
          rw [Function.update_of_ne (by simp only [j,ne_eq,Fin.succ_inj,hk,not_false_eq_true])]
          simp [f,front,hk]
    have h1 : j ≠ (0 : Fin (n+1)).succ := fun h =>
      Fin.succ_ne_zero i (Fin.succ_injective _ h)
    rw [e, AlternatingMap.map_update_add, AlternatingMap.map_update_add,
      AlternatingMap.map_update_smul, AlternatingMap.map_update_smul,
      AlternatingMap.map_update_self _ _ (Fin.succ_ne_zero i.succ),
      AlternatingMap.map_update_self _ _ h1, Function.update_eq_self, ih]
    simp

theorem leading_nonzero (A : Fin (n+2) → Mat K d)
    (hu : alt K (n+2) A ≠ 0) :
    ∃ σ : Perm (Fin (n+2)), br (A (σ 0)) (A (σ (0 : Fin (n+1)).succ)) ≠ 0 := by
  by_cases h : ∀ i j, br (A i) (A j) = 0
  · have hc (i j) : Commute (A i) (A j) := sub_eq_zero.mp (h i j)
    let B : Fin n → Mat K d := fun i => A i.succ.succ
    have e : front (A 0) (front (A (0 : Fin (n+1)).succ) B) = A := by
      change Fin.cons (A 0) (Fin.cons ((Fin.tail A) 0) (Fin.tail (Fin.tail A))) = A
      rw [Fin.cons_self_tail,Fin.cons_self_tail]
    apply False.elim
    apply hu
    have t := pair_front (K:=K) (A 0) (A (0 : Fin (n+1)).succ) B
      (fun _ => hc _ _) (fun _ => hc _ _)
    rw [e,h,zero_mul,smul_zero] at t
    exact t
  push Not at h
  obtain ⟨i,j,hij⟩ := h
  have hne : j ≠ i := by rintro rfl; simp [br] at hij
  let τ := swap 0 i
  have hz : 0 ≠ τ j := by
    intro e
    exact hne (τ.injective (e.symm.trans (swap_apply_right 0 i).symm))
  let k := (0 : Fin (n+1)).succ
  refine ⟨τ * swap k (τ j), ?_⟩
  rw [Perm.mul_apply,Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm hz]
  simpa [τ] using hij

theorem leading_pair [NeZero d] (A : Fin (n+2) → Mat K d)
    (hu : IsUnit (alt K (n+2) A)) :
    ∃ σ : Perm (Fin (n+2)), br (A (σ 0)) (A (σ (0 : Fin (n+1)).succ)) ≠ 0 := by
  exact leading_nonzero A hu.ne_zero

theorem split_line (A : Fin (n+2) → Mat K d) (Z : Mat K d)
    (hu : alt K (n+2) A ≠ 0) (hl : OnLine A Z) :
    ∃ (X Y : Mat K d) (B : Fin n → Mat K d) (r : K) (s : ℤˣ),
      r ≠ 0 ∧ br X Y = r • Z ∧ (∀ i, Commute X (B i)) ∧ (∀ i, Commute Y (B i)) ∧
      OnLine B Z ∧ (↑(n/2+1 : ℕ) : K) • (br X Y * alt K n B) = s • alt K (n+2) A ∧
      ∀ W, (∀ i, Commute W (A i)) → Commute W X ∧ Commute W Y ∧ ∀ j, Commute W (B j) := by
  obtain ⟨σ,hσ⟩ := leading_nonzero A hu
  let T := A ∘ σ
  let X := T 0
  let Y := T (0 : Fin (n+1)).succ
  let D : Fin n → Mat K d := fun i => T i.succ.succ
  have he : front X (front Y D) = T := by
    change Fin.cons (T 0) (Fin.cons ((Fin.tail T) 0) (Fin.tail (Fin.tail T))) = T
    rw [Fin.cons_self_tail, Fin.cons_self_tail]
  obtain ⟨r,hr⟩ : ∃ r : K, br X Y = r • Z := hl _ _
  have hr0 : r ≠ 0 := fun e => hσ (hr.trans (by simp [e]))
  have aux (L : Fin (n+2)) (i : Fin n) : ∃ u : K, br (T L) (D i) = u • br X Y := by
    obtain ⟨s,hs⟩ := hl (σ L) (σ i.succ.succ)
    exact ⟨s/r, by rw [hr,smul_smul,div_mul_cancel₀ _ hr0]; exact hs⟩
  choose u hu' using aux 0
  choose v hv' using aux (0 : Fin (n+1)).succ
  let B := fun i => D i + v i • X - u i • Y
  have hx (i) : Commute X (B i) := by
    have t : br X (D i) = u i • br X Y := hu' i
    unfold br at t
    show X * B i = B i * X
    unfold B
    rw [mul_sub,sub_mul,mul_add,add_mul,mul_smul_comm,mul_smul_comm,
      smul_mul_assoc,smul_mul_assoc,sub_eq_iff_eq_add.mp t,smul_sub]
    abel
  have hy (i) : Commute Y (B i) := by
    have t : br Y (D i) = v i • br X Y := hv' i
    unfold br at t
    show Y * B i = B i * Y
    unfold B
    rw [mul_sub,sub_mul,mul_add,add_mul,mul_smul_comm,mul_smul_comm,
      smul_mul_assoc,smul_mul_assoc,sub_eq_iff_eq_add.mp t,smul_sub]
    abel
  have ht : alt K (n+2) (front X (front Y B)) = Perm.sign σ • alt K (n+2) A := by
    unfold B
    rw [shear,he]
    exact AlternatingMap.map_perm _ _ _
  rw [pair_front X Y B hx hy, ← Nat.cast_smul_eq_nsmul K] at ht
  let U := Submodule.span K (Set.range A)
  have mem (i) : T i ∈ U := Submodule.subset_span ⟨σ i,rfl⟩
  have hm (i) : B i ∈ U := U.sub_mem (U.add_mem (mem _) (U.smul_mem _ (mem _)))
    (U.smul_mem _ (mem _))
  refine ⟨X,Y,B,r,Perm.sign σ,hr0,hr,hx,hy,fun i j => extend_line hl (hm i) (hm j),ht,?_⟩
  intro W hw
  have hw' (i) : Commute W (T i) := hw _
  exact ⟨hw' _,hw' _,fun i =>
    ((hw' _).add_right ((hw' _).smul_right _)).sub_right ((hw' _).smul_right _)⟩

private theorem reduce [NeZero d] (A : Fin (n+2) → Mat K d) (Z : Mat K d)
    (hu : IsUnit (alt K (n+2) A)) (hl : OnLine A Z) :
    ∃ (X Y : Mat K d) (B : Fin n → Mat K d),
      br X Y = Z ∧ (∀ i, Commute X (B i)) ∧ (∀ i, Commute Y (B i)) ∧
      OnLine B Z ∧ IsUnit (alt K n B) ∧ IsUnit Z ∧ (↑(n/2+1 : ℕ) : K) ≠ 0 ∧
      ∀ W, (∀ i, Commute W (A i)) → Commute W X ∧ Commute W Y ∧ ∀ j, Commute W (B j) := by
  obtain ⟨X,Y,B,r,s,hr0,hr,hx,hy,hb,hv,hw⟩ := split_line A Z hu.ne_zero hl
  have ht : IsUnit ((↑(n/2+1 : ℕ) : K) • (br X Y * alt K n B)) := by
    rw [hv]
    rcases Int.units_eq_one_or s with e|e <;> simpa [e,Units.smul_def] using hu
  have hn : (↑(n/2+1 : ℕ) : K) ≠ 0 := fun e => ht.ne_zero (by rw [e,zero_smul])
  rw [unit_scale _ hn,unit_factors,hr,unit_scale _ hr0] at ht
  refine ⟨r⁻¹ • X,Y,B,?_,fun i => (hx i).smul_left _,hy,hb,ht.2,ht.1,hn,?_⟩
  · rw [br,smul_mul_assoc,mul_smul_comm,← smul_sub]
    change r⁻¹ • br X Y = _
    rw [hr,inv_smul_smul₀ hr0]
  intro W h
  obtain ⟨e,f,g⟩ := hw W h
  exact ⟨e.smul_right _,f,g⟩

def Paired {a : ℕ} (P Q : Fin a → Mat K d) (Z : Mat K d) : Prop :=
  (∀ i j, br (P i) (P j) = 0) ∧ (∀ i j, br (Q i) (Q j) = 0) ∧
  ∀ i j, br (P i) (Q j) = if i = j then Z else 0

private theorem normalize [NeZero d] {a : ℕ} (e : n/2 = a) (A : Fin n → Mat K d)
    (Z : Mat K d) (hu : IsUnit (alt K n A)) (hl : OnLine A Z) :
    (∀ j : ℕ, 0 < j → j ≤ a → (j : K) ≠ 0) ∧ (0 < a → IsUnit Z) ∧
    ∃ P Q : Fin a → Mat K d, Paired P Q Z ∧
      ∀ W, (∀ i, Commute W (A i)) → ∀ i, Commute W (P i) ∧ Commute W (Q i) := by
  induction a generalizing n with
  | zero =>
    refine ⟨fun j hj h => (by omega),fun h => (by omega),Fin.elim0,Fin.elim0,?_,?_⟩
    · exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    · exact fun _ _ i => Fin.elim0 i
  | succ a ih =>
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    obtain ⟨X,Y,B,hxy,hx,hy,hb,hub,hz,hn,hw⟩ := reduce A Z hu hl
    have ek : k/2 = a := by omega
    obtain ⟨h',_,P,Q,⟨pp,qq,pq⟩,hc⟩ := ih ek B hub hb
    refine ⟨?_,fun _ => hz, front X P, front Y Q,?_,?_⟩
    · intro j hj hj'
      by_cases h : j = a+1
      · rwa [ek, ← h] at hn
      exact h' j hj (by omega)
    · have hX := hc X hx
      have hY := hc Y hy
      constructor
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact sub_self _
        · exact sub_eq_zero.mpr (hX _).1.eq
        · exact sub_eq_zero.mpr (hX _).1.symm.eq
        · exact pp _ _
      constructor
      · intro i j
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact sub_self _
        · exact sub_eq_zero.mpr (hY _).2.eq
        · exact sub_eq_zero.mpr (hY _).2.symm.eq
        · exact qq _ _
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · simpa [front] using hxy
      · rename_i j
        rw [ite_eq_right (Fin.succ_ne_zero j).symm]
        exact sub_eq_zero.mpr (hX _).2.eq
      · rename_i i
        rw [ite_eq_right (Fin.succ_ne_zero i)]
        exact sub_eq_zero.mpr (hY _).1.symm.eq
      · simpa [front] using pq _ _
    intro W hW i
    obtain ⟨h₁,h₂,h₃⟩ := hw W hW
    cases i using Fin.cases
    · exact ⟨h₁,h₂⟩
    · exact hc W h₃ _

theorem line_necessary [NeZero d] (p : ℕ) [CharP K p] [NeZero p] (hn : 4 ≤ n)
    (A : Fin n → Mat K d) (Z : Mat K d) (hu : IsUnit (alt K n A)) (hl : OnLine A Z) :
    n/2 < p ∧ p^(n/2) ∣ d := by
  obtain ⟨h,hz,P,Q,⟨hp,hq,hb⟩,_⟩ := normalize rfl A Z hu hl
  exact ⟨lt_of_not_ge (fun e => h p (NeZero.pos p) e (CharP.cast_eq_zero K p)),
    common_bracket_dvd p (by omega) P Q Z (hz (by omega)) hp hq hb⟩

theorem line_singular [CharZero K] [NeZero d] (hn : 4 ≤ n)
    (A : Fin n → Mat K d) (Z : Mat K d) (hl : OnLine A Z) :
    ¬ IsUnit (alt K n A) := by
  intro hu
  obtain ⟨_,hz,P,Q,⟨hp,_,hb⟩,_⟩ := normalize rfl A Z hu hl
  have hZ := hz (by omega)
  let i : Fin (n/2) := ⟨0,by omega⟩
  let j : Fin (n/2) := ⟨1,by omega⟩
  have c := central_of_cross (hp i j) (show br (P i) (Q j) = 0 by
    rw [hb,ite_eq_right (show i ≠ j from Fin.ne_of_val_ne (by exact Nat.zero_ne_one))])
  rw [hb,ite_eq_left rfl] at c
  have e : br (P i) (Z⁻¹ * Q i) = 1 := by
    apply hZ.mul_left_cancel
    have z := (isUnit_iff_isUnit_det Z).mp hZ
    rw [br,mul_sub,← mul_assoc,← sub_eq_zero.mp c,mul_assoc,← mul_assoc Z,
      mul_nonsing_inv Z z,one_mul,← mul_assoc,← mul_assoc Z,mul_nonsing_inv Z z,one_mul,mul_one]
    simpa [br] using hb i i
  have h := congrArg trace e
  rw [br,trace_sub,trace_mul_comm,sub_self,trace_one,Fintype.card_fin] at h
  exact (Nat.cast_ne_zero.mpr (NeZero.ne d)) h.symm

end GC

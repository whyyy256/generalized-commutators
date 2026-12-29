module

public import Commutators.Directions
public import Commutators.Spectrum

/-! The one-direction obstruction needs only non-nilpotence.
We use the stable range of the ordinary bracket, without extending scalars. -/
@[expose] public noncomputable section
open Module LinearMap
namespace GC
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {n d : ℕ}

theorem central_nil (X Y : End K V) (hx : Commute (br X Y) X)
    (hy : Commute (br X Y) Y) : IsNilpotent (br X Y) := by
  let Z := br X Y
  obtain ⟨k,_,hk⟩ := Z.exists_ker_pow_eq_ker_pow_succ
  let U := (Z^k).range
  have stable (T : End K V) (h : Commute Z T) : ∀ x ∈ U, T x ∈ U := by
    rintro _ ⟨x,rfl⟩
    exact ⟨T x,congrArg (fun L : End K V => L x) (h.pow_left k).eq⟩
  let A := X.restrict (stable X hx)
  let B := Y.restrict (stable Y hy)
  let D := Z.restrict (stable Z (Commute.refl _))
  have he : br A B = D := by ext; rfl
  have hc : D*A = A*D := by
    ext x
    exact congrArg (fun L : End K V => L x.val) hx.eq
  have hu : IsUnit D := by
    rw [LinearMap.isUnit_iff_ker_eq_bot,ker_eq_bot']
    rintro ⟨_,x,rfl⟩ h
    have hh : x ∈ (Z^(k+1)).ker := by
      rw [mem_ker,pow_succ']
      exact congrArg Subtype.val h
    rw [← hk] at hh
    exact Subtype.ext hh
  obtain ⟨T,ht,th⟩ := isUnit_iff_exists.mp hu
  have tc : T*A = A*T := by
    apply hu.mul_left_cancel
    rw [← mul_assoc,ht,one_mul,← mul_assoc,hc,mul_assoc,ht,mul_one]
  have hb : br A (B*T) = 1 := by
    rw [br,← mul_assoc,mul_assoc B,tc,← mul_assoc,← sub_mul]
    change br A B * T = _
    rw [he,ht]
  have tr := congrArg (trace K U) hb
  rw [br,map_sub,trace_mul_comm K A,sub_self,trace_one] at tr
  have hz : finrank K U = 0 := Nat.cast_eq_zero.mp tr.symm
  refine ⟨k,?_⟩
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)

theorem central_nil_matrix (X Y : Mat K d) (hx : Commute (br X Y) X)
    (hy : Commute (br X Y) Y) : IsNilpotent (br X Y) := by
  let f : Mat K d ≃ₐ[K] End K (Fin d → K) := Matrix.toLinAlgEquiv'
  have t : f (br X Y) = br (f X) (f Y) := by simp [br]
  have h := central_nil (f X) (f Y) (t ▸ hx.map f) (t ▸ hy.map f)
  rw [← t] at h
  simpa using h.map f.symm

omit [CharZero K] in
theorem commute_alt (Z : Mat K d) (A : Fin n → Mat K d) (h : ∀ i, Commute Z (A i)) :
    Commute Z (alt K n A) := by
  rw [expansion]
  refine Commute.sum_right _ _ _ fun σ _ => ?_
  have e : Commute Z (word (A ∘ σ)) := by
    apply Commute.list_prod_right
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact h _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he
  · simpa [he,Units.smul_def] using e
  · simpa [he,Units.smul_def] using e.neg_right

theorem line_nilpotent (hn : 4 ≤ n) (A : Fin n → Mat K d) (Z : Mat K d) (h : OnLine A Z) :
    IsNilpotent (alt K n A) := by
  by_cases hz : alt K n A = 0
  · rw [hz]; exact ⟨1,pow_one _⟩
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2+2 := ⟨n-4,by omega⟩
  obtain ⟨X,Y,B,r,s,_,hr,hx,hy,hb,e,_⟩ := split_line A Z hz h
  have hne : alt K (k+2) B ≠ 0 := by
    intro h0
    rw [h0,mul_zero,smul_zero] at e
    rcases Int.units_eq_one_or s with hs|hs <;> simp [hs,Units.smul_def] at e
    · exact hz e.symm
    · exact hz e
  obtain ⟨σ,hσ⟩ := leading_nonzero B hne
  let i := σ 0
  let j := σ (0 : Fin (k+1)).succ
  obtain ⟨c,hc⟩ := hb i j
  have hcz : c ≠ 0 := fun z => hσ (hc.trans (by rw [z,zero_smul]))
  have comm (M : Mat K d) (hm : ∀ t, Commute M (B t)) : Commute (br X Y) M := by
    have h' : Commute (br (B i) (B j)) M :=
      ((hm i).symm.mul_left (hm j).symm).sub_left ((hm j).symm.mul_left (hm i).symm)
    rw [hc] at h'
    have e' := h'.smul_left c⁻¹
    rw [inv_smul_smul₀ hcz] at e'
    rw [hr]
    exact e'.smul_left _
  have nb := central_nil_matrix X Y (comm X hx) (comm Y hy)
  have hc' : Commute (br X Y) (alt K (k+2) B) := by
    have fx := commute_alt X B hx
    have fy := commute_alt Y B hy
    exact (fx.mul_left fy).sub_left (fy.mul_left fx)
  have t := (hc'.isNilpotent_mul_right nb).smul (↑((k+2)/2+1 : ℕ) : K)
  rw [e] at t
  rcases Int.units_eq_one_or s with hs|hs
  · simpa [hs,Units.smul_def] using t
  · simpa [hs,Units.smul_def] using t.neg

theorem nonnil_two (hn : 4 ≤ n) (A : Fin n → Mat K d) (h : ¬ IsNilpotent (alt K n A)) :
    2 ≤ finrank K (brackets A) := by
  by_contra! ht
  obtain ⟨Z,hZ⟩ := (brackets_le_one A).mp (by omega)
  exact h (line_nilpotent hn A Z hZ)

end GC

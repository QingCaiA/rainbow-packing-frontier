import Pack.Tight

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S W H : Finset V} {v x y : V} {k : ℕ}

def Quiet (S : Finset V) : Prop := ¬∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Tri G a b c

omit [LinearOrder V] in
theorem quiet_sub (hn : Quiet G S) (sub : W ⊆ S) : Quiet G W := by
  rintro ⟨a,ha,b,hb,c,hc,ht⟩
  exact hn ⟨a,sub ha,b,sub hb,c,sub hc,ht⟩

theorem independent_gap {X : Finset V} (sub : X ⊆ S) (hi : Indep G X) (hx : x ∈ X) :
    X.card ≤ (gap G S x).card + 1 := by
  have h : X.erase x ⊆ gap G S x := by
    intro y hy
    obtain ⟨ne,hm⟩ := mem_erase.mp hy
    exact mem_filter.mpr ⟨sub hm,ne,hi x hx y hm⟩
  have hc := card_le_card h
  rw [card_erase_of_mem hx] at hc
  omega

/-- Each vertex is missing at most the one-triangle shortfall in neighbours. -/
theorem local_defect (hn : Quiet G S) (hv : v ∈ S) :
    ((gap G S v).card : ℤ) + score G S ≤ (S.card : ℤ) - 1 := by
  induction S using Finset.strongInductionOn generalizing v with
  | _ S ih =>
    obtain ⟨X,hX,he⟩ := star_select G (S.erase v) v
    have hi := independent_star G hn hv hX
    have h1 := score_erase G hv
    have hp := card_pos.mpr ⟨v,hv⟩
    have h2 := card_erase_of_mem hv
    rcases X.eq_empty_or_nonempty with h|⟨x,hx⟩
    · rw [h,card_empty] at he
      rcases (S.erase v).eq_empty_or_nonempty with hc|hc
      · rw [← he,hc,show score G ∅ = 0 by simp [score,colors,holes,edges,pairs]] at h1
        omega
      have := single G hc (quiet_sub G hn (erase_subset v S))
      omega
    have h3 := ih _ (erase_ssubset hv) (quiet_sub G hn (erase_subset v S)) (hX.1 hx)
    have h4 := independent_gap G hX.1 hi hx
    omega

/-- Quadratic stability of the edge-plus-colour inequality. -/
theorem single_holes {r : ℕ} (hn : Quiet G S)
    (hd : (S.card : ℤ) - 1 - score G S ≤ r) :
    (holes G S).card ≤ r*(r+1) := by
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hS
    · simp [holes,pairs]
    obtain ⟨v,hv,hmax⟩ := exists_max_image S (fun a => (gap G S a).card) hS
    have hq := holes_erase G hv
    have hvd := local_defect G hn hv
    have hvq : (gap G S v).card ≤ r := by omega
    have hn' := quiet_sub G hn (erase_subset v S)
    have hsm := erase_ssubset hv
    have hs := card_erase_of_mem hv
    have hp := card_pos.mpr hS
    obtain ⟨X,hX,he⟩ := star_select G (S.erase v) v
    have hi := independent_star G hn hv hX
    have h1 := score_erase G hv
    have hxbound : X.card ≤ (gap G S v).card + 1 := by
      rcases X.eq_empty_or_nonempty with rfl|⟨x,hx⟩
      · simp
      have sub := hX.1.trans (erase_subset v S)
      exact (independent_gap G sub hi hx).trans (Nat.add_le_add_right (hmax _ (sub hx)) _)
    have hd' : ((S.erase v).card : ℤ) - 1 - score G (S.erase v) ≤ r := by omega
    by_cases zero : (gap G S v).card = 0
    · have := ih _ hsm hn' hd'
      omega
    have hr : (r-1)*(r-1+1) + 2*r = r*(r+1) := by
      obtain ⟨s,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
      rw [eq,Nat.succ_eq_add_one,Nat.add_sub_cancel]
      ring
    by_cases light : X.card ≤ (gap G S v).card
    · have h2 := ih _ hsm hn' (r := r-1) (by omega)
      omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
    have hx' := hX.1 hx
    have hm := tight G hn hv hmax hX (by omega) (by omega) hx
    have hm' := independent_gap G hX.1 hi hx
    have hg : (gap G (S.erase v) x).card ≤ (gap G S v).card := by
      refine le_trans (card_le_card ?_) (hmax _ (mem_of_mem_erase hx'))
      intro y hy
      exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    have h3 := score_erase G hx'
    have h4 := holes_erase G hx'
    have h5 := card_erase_of_mem hx'
    have h6 := card_pos.mpr (show (S.erase v).Nonempty from ⟨_,hx'⟩)
    have h7 := ih ((S.erase v).erase x) (ssubset_trans (erase_ssubset hx') hsm) (quiet_sub G hn' (erase_subset x _))
      (r := r-1) (by omega)
    omega

end Pack

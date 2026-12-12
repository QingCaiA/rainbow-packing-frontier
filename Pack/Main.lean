import Pack.Envelope

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S W H : Finset V} {v x y : V} {k : ℕ}

theorem remove_three {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ht : Tri G a b c) (hn : ¬ Has G S (k+1)) :
    (S \ {a,b,c}) ⊂ S ∧ (S \ {a,b,c}).card + 3 = S.card ∧
      ¬ Has G (S \ {a,b,c}) k := by
  have sub : ({a,b,c} : Finset V) ⊆ S :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have he : ({a,b,c} : Finset V).card = 3 := by
    simp [distinct G ht.1,distinct G ht.2.1,distinct G ht.2.2.1]
  have h := card_sdiff_add_card_eq_card sub
  rw [he] at h
  refine ⟨⟨sdiff_subset,fun h' => (mem_sdiff.mp (h' ha)).2 (by simp)⟩,h,?_⟩
  rintro ⟨H,hp⟩
  have out (y : V) (hy : y ∈ ({a,b,c} : Finset V)) : y ∉ H :=
    fun hy' => (mem_sdiff.mp (pack_sub G hp hy')).2 hy
  exact hn ⟨_, (enlarge G hp sdiff_subset).add ha hb hc
    (out a (by simp)) (out b (by simp)) (out c (by simp)) ht⟩

theorem choose_double (m : ℕ) :
    2 * (((m+1).choose 2 : ℕ) : ℤ) = (m : ℤ)*(m+1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right,Nat.cast_add]
    push_cast at *
    linarith

/-- Structural alternative for a packing with no essential vertex. -/
theorem cheap_triangle {r : ℕ} (hk : 1 ≤ k) (rp : 1 ≤ r) (hr : Width G S r)
    (hn : ¬ Has G S (k+1)) (packs : ∀ v ∈ S, Has G (S.erase v) k)
    (ne : S.Nonempty) (hl : ∀ x ∈ S, 2 ≤ inside G S x) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Tri G a b c ∧
      score G S - score G (S \ {a,b,c}) ≤
        (cut r k : ℤ) + 2*(k:ℤ) - 1 + (if S.card+1 < cut r k then 2*((k:ℤ)-1) else 0) := by
  obtain ⟨a,ha,hm⟩ := exists_min_image S (inside G S) ne
  obtain ⟨H,hp⟩ := packs a ha
  have hpa := enlarge G hp (erase_subset a S)
  have na : a ∉ H := fun e => (mem_erase.mp (pack_sub G hp e)).1 rfl
  have h1 := coarse G hpa hn na ha hm
  have h2 := pay_pivot (n := S.card) hk rp (hl a ha) h1
    (fun h => threshold_minimum G hpa hn hr rp hk h hm)
  obtain ⟨b,hb,c,hc,ht,h⟩ := pivot_cost G hn hr ha hm (hl a ha) packs
  exact ⟨a,ha,b,hb,c,hc,ht,h.trans h2⟩

theorem quiet_of_no_one (hn : ¬Has G S 1) : Quiet G S := by
  rintro ⟨a,ha,b,hb,c,hc,ht⟩
  exact hn ⟨_,(Packing.nil S).add ha hb hc (by simp) (by simp) (by simp) ht⟩

/-- A uniform bound down to order one. -/
theorem envelope {r : ℕ} (rp : 1 ≤ r) (hr : Width G S r) (ne : S.Nonempty)
    (hn : ¬ Has G S (k+1)) : 2*score G S ≤ cap r k S.card := by
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
    by_cases hk : k = 0
    · subst k
      rw [cap_zero]
      have := single G ne (quiet_of_no_one G hn)
      omega
    have hk' : 1 ≤ k := by omega
    have pos := card_pos.mpr ne
    by_cases tiny : S.card ≤ 3
    · have h1 := total_pairs G S
      have h2 : (colors G S).card ≤ (edges G S).card := card_image_le
      have h3 : S.card.choose 2 ≤ 3 := Nat.choose_le_choose 2 (show S.card ≤ 3 from tiny)
      have hh : 5*(k:ℤ)+4 ≤ (max S.card (cut r k) : ℕ) := by unfold cut; omega
      have hpos : 1 ≤ (k:ℤ) := by omega
      have big : 6 ≤ cap r k S.card := by
        unfold cap
        nlinarith only [hh,hpos,mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg k),
          Int.natCast_nonneg S.card]
      unfold score
      omega
    have small (W : Finset V) (hw : W ⊂ S) (nW : 1 ≤ W.card) (hw' : ¬Has G W k) :
        2*score G W ≤ cap r (k-1) W.card := by
      exact ih W hw (width_sub G hr hw.1) (card_pos.mp nW) (by rw [Nat.sub_add_cancel hk']; exact hw')
    by_cases hl : ∃ v ∈ S, inside G S v ≤ 1
    · obtain ⟨v,hv,h⟩ := hl
      have h1 : 2*score G (S.erase v) ≤ cap r k (S.erase v).card := by
        rcases (S.erase v).eq_empty_or_nonempty with e|e
        · rw [e]
          simpa [score,colors,holes,edges,pairs] using cap_empty r k hk'
        apply ih _ (erase_ssubset hv) (width_sub G hr (erase_subset _ _)) e
        rintro ⟨H,hp⟩
        exact hn ⟨_,enlarge G hp (erase_subset _ _)⟩
      rw [card_erase_of_mem hv] at h1
      have := cap_light r k S.card pos
      have := lost_le G hv
      omega
    by_cases he : ∃ v ∈ S, ¬Has G (S.erase v) k
    · obtain ⟨v,hv,h⟩ := he
      have h1 := small _ (erase_ssubset hv) (by rw [card_erase_of_mem hv]; omega) h
      rw [card_erase_of_mem hv] at h1
      have := cap_drop r k S.card hk' pos
      have := erase_cost G hv
      omega
    have packs : ∀ v ∈ S, Has G (S.erase v) k :=
      fun v hv => Classical.byContradiction fun bad => he ⟨v,hv,bad⟩
    have heavy : ∀ x ∈ S, 2 ≤ inside G S x := by
      intro x hx
      have h : ¬ inside G S x ≤ 1 := fun e => hl ⟨x,hx,e⟩
      omega
    obtain ⟨a,ha,b,hb,c,hc,ht,hcost⟩ := cheap_triangle G hk' rp hr hn packs ne heavy
    obtain ⟨sub,eq,bad⟩ := remove_three G ha hb hc ht hn
    have h1 := small _ sub (by omega) bad
    rw [show (S \ {a,b,c}).card = S.card-3 by omega] at h1
    have := cap_triple r k S.card hk' (by omega)
    omega

end Pack

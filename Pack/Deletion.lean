import Pack.Stars

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S W H : Finset V} {v x y : V} {k : ℕ}

/-- The one-triangle bound, also for incomplete hosts. -/
theorem single (h : S.Nonempty)
    (hn : ¬∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Tri G a b c) :
    score G S ≤ (S.card : ℤ) - 1 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨a,ha,hmax⟩ := exists_max_image S (fun a => (gap G S a).card) h
    by_cases he : S.erase a = ∅
    · have hh := erase_cost G ha
      rw [he,show score G ∅ = 0 by simp [score,colors,holes,edges,pairs]] at hh
      simpa only [zero_add] using hh
    have hsmall := ih (S.erase a) (erase_ssubset ha) (nonempty_iff_ne_empty.mpr he)
      (by
        rintro ⟨x,hx,y,hy,z,hz,ht⟩
        exact hn ⟨x,mem_of_mem_erase hx,y,mem_of_mem_erase hy,z,mem_of_mem_erase hz,ht⟩)
    obtain ⟨X,hX,hc⟩ := star_select G (S.erase a) a
    have hX' : X.card ≤ (gap G S a).card + 1 := by
      rcases X.eq_empty_or_nonempty with rfl|⟨x,hx⟩
      · simp
      have sub : X.erase x ⊆ gap G S x := by
        intro y hy
        obtain ⟨hxy,hy'⟩ := mem_erase.mp hy
        exact mem_filter.mpr ⟨mem_of_mem_erase (hX.1 hy'),hxy,fun hadj =>
          hn ⟨a,ha,x,mem_of_mem_erase (hX.1 hx),y,mem_of_mem_erase (hX.1 hy'),
            star_pair G hX hx hy' hadj⟩⟩
      have ht := (card_le_card sub).trans (hmax x (mem_of_mem_erase (hX.1 hx)))
      rw [card_erase_of_mem hx] at ht
      omega
    rw [card_erase_of_mem ha] at hsmall
    have hpos := card_pos.mpr h
    have hcost := score_erase G ha
    omega

theorem triangle_cost {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ht : Tri G a b c) (W : Finset V) (hw : W = S \ {a,b,c})
    (I : Finset ℕ) (hi' : I = {G.col a b,G.col a c,G.col b c}) :
    score G S ≤ score G W + 3 +
      ((fresh G W a \ I).card - ((gap G S a).card : ℤ)) +
      ((fresh G W b \ I).card - ((gap G S b).card : ℤ)) +
      ((fresh G W c \ I).card - ((gap G S c).card : ℤ)) := by
  let D := ((colors G W ∪ I) ∪ (fresh G W a \ I)) ∪ (fresh G W b \ I)
  let E := D ∪ (fresh G W c \ I)
  have cover (p q : V) (hp : p ∈ ({a,b,c} : Finset V)) (hq : q ∈ S) (had : G.adj p q)
      (hn : G.col p q ∉ colors G W) : G.col p q ∈ E := by
    by_cases hm : q ∈ ({a,b,c} : Finset V)
    · have hi : G.col p q ∈ I := by
        simp only [mem_insert,mem_singleton] at hp hm
        rcases hp with rfl|rfl|rfl <;> rcases hm with rfl|rfl|rfl
        all_goals first | exact (G.loop _ had).elim | simp [hi',G.flip]
      simp [E,D,hi]
    by_cases cli : G.col p q ∈ I
    · simp [E,D,cli]
    have hq' : q ∈ W := by rw [hw]; exact mem_sdiff.mpr ⟨hq,hm⟩
    have hf : G.col p q ∈ fresh G W p := (fresh_mem G).mpr ⟨q,hq',had,hn,rfl⟩
    have hf' := mem_sdiff.mpr ⟨hf,cli⟩
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> simp only [E,D,mem_union] <;> tauto
  have sub : colors G S ⊆ E := by
    intro i hi
    by_cases hn : i ∈ colors G W
    · simp [E,D,hn]
    obtain ⟨p,hp,q,hq,had,rfl⟩ := (mem_colors G).mp hi
    by_cases h : p ∈ ({a,b,c} : Finset V)
    · exact cover p q h hq had hn
    by_cases h' : q ∈ ({a,b,c} : Finset V)
    · rw [G.flip p q] at hn ⊢
      exact cover q p h' hp (G.symm had) hn
    exact (hn ((mem_colors G).mpr ⟨p,by rw [hw]; exact mem_sdiff.mpr ⟨hp,h⟩,
      q,by rw [hw]; exact mem_sdiff.mpr ⟨hq,h'⟩,had,rfl⟩)).elim
  have hI : I.card ≤ 3 := by
    rw [hi']
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (by simp)))
  have h1 := card_union_le (colors G W) I
  have h2 := card_union_le (colors G W ∪ I) (fresh G W a \ I)
  have h3 : D.card ≤ _ := card_union_le ((colors G W ∪ I) ∪ (fresh G W a \ I)) (fresh G W b \ I)
  have h4 := (card_le_card sub).trans (card_union_le D (fresh G W c \ I))
  have h5 := holes_triple G ha hb hc ht
  rw [← hw] at h5
  unfold score
  omega

end Pack

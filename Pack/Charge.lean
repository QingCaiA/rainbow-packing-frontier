import Pack.Pivot
namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S W : Finset V} {a b c : V} {r : ℕ}

/-- Count the pivot before the remaining two rows. -/
theorem charge (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ht : Tri G a b c)
    (h₁ : G.col a b ∉ colors G (S.erase a))
    (h₂ : (r : ℤ) < inside G S a → G.col a c ∉ colors G (S.erase a))
    (hw : W = S \ {a,b,c}) (I : Finset ℕ) (hi : I = {G.col a b,G.col a c,G.col b c}) :
    score G S ≤ score G W + inside G S a + (if (r : ℤ) < inside G S a then 1 else 2) +
      ((fresh G W b \ I).card - ((gap G S b).card : ℤ)) +
      ((fresh G W c \ I).card - ((gap G S c).card : ℤ)) := by
  let J := I ∩ colors G (S.erase a)
  have hj : (J.card : ℤ) ≤ (if (r : ℤ) < inside G S a then 1 else 2) := by
    split
    next h =>
      have sub : J ⊆ {G.col b c} := by
        intro i m
        obtain ⟨m,n⟩ := mem_inter.mp m
        rw [hi,mem_insert,mem_insert] at m
        rcases m with rfl|rfl|m
        · exact (h₁ n).elim
        · exact (h₂ h n).elim
        · exact m
      have hh := card_le_card sub
      rw [card_singleton] at hh
      omega
    next =>
      have sub : J ⊆ {G.col a c,G.col b c} := by
        intro i m
        obtain ⟨m,n⟩ := mem_inter.mp m
        rw [hi,mem_insert] at m
        exact m.resolve_left (fun e => h₁ (e ▸ n))
      have hh := (card_le_card sub).trans (card_insert_le _ _)
      rw [card_singleton] at hh
      omega
  let D := (colors G W ∪ J) ∪ (fresh G W b \ I)
  let E := D ∪ (fresh G W c \ I)
  have rem (z : V) (hz : z ∈ S.erase a) (nz : z ∉ ({b,c} : Finset V)) : z ∈ W := by
    rw [hw,mem_sdiff,mem_insert]
    exact ⟨mem_of_mem_erase hz,not_or.mpr ⟨(mem_erase.mp hz).1,nz⟩⟩
  have cover (p q : V) (hp : p ∈ ({b,c} : Finset V)) (hq : q ∈ S.erase a)
      (had : G.adj p q) (hn : G.col p q ∉ colors G W) (ni : G.col p q ∉ I) :
      G.col p q ∈ E := by
    have nq : q ∉ ({b,c} : Finset V) := by
      intro m
      simp only [mem_insert,mem_singleton] at hp m
      apply ni
      rcases hp with rfl|rfl <;> rcases m with rfl|rfl
      all_goals first | exact (G.loop _ had).elim | simp [hi,G.flip]
    have f := mem_sdiff.mpr ⟨(fresh_mem G).mpr ⟨q,rem q hq nq,had,hn,rfl⟩,ni⟩
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact mem_union_left _ (mem_union_right _ f)
    · exact mem_union_right _ f
  have sub : colors G (S.erase a) ⊆ E := by
    intro i h
    by_cases hn : i ∈ colors G W
    · simp [E,D,hn]
    by_cases ni : i ∈ I
    · have m : i ∈ J := mem_inter.mpr ⟨ni,h⟩
      simp [E,D,m]
    obtain ⟨p,hp,q,hq,had,rfl⟩ := (mem_colors G).mp h
    by_cases m : p ∈ ({b,c} : Finset V)
    · exact cover p q m hq had hn ni
    by_cases n : q ∈ ({b,c} : Finset V)
    · rw [G.flip p q] at hn ni ⊢
      exact cover q p n hp (G.symm had) hn ni
    exact (hn ((mem_colors G).mpr ⟨p,rem p hp m,q,rem q hq n,had,rfl⟩)).elim
  have d1 := card_union_le (colors G W) J
  have d2 : D.card ≤ _ := card_union_le (colors G W ∪ J) (fresh G W b \ I)
  have d3 := (card_le_card sub).trans (card_union_le D (fresh G W c \ I))
  have d4 := holes_triple G ha hb hc ht
  rw [← hw] at d4
  have d5 := holes_erase G ha
  have d6 := lost_eq G ha
  unfold score at d6 ⊢
  omega

end Pack

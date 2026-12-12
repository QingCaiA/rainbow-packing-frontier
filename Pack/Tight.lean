import Pack.Deletion

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S X : Finset V} {v x : V}

theorem independent_star
    (hn : ¬∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Tri G a b c)
    (hv : v ∈ S) (hX : Star G (S.erase v) v X) : Indep G X := by
  intro u hu w hw ha
  exact hn ⟨v,hv,u,mem_of_mem_erase (hX.1 hu),w,mem_of_mem_erase (hX.1 hw),
    star_pair G hX hu hw ha⟩

/-- At equality every leaf has the same neighbours off the star. On each
common neighbour of the centre, all those leaf edges repeat the centre colour. -/
theorem tight
    (hn : ¬∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Tri G a b c)
    (hv : v ∈ S) (hmax : ∀ y ∈ S, (gap G S y).card ≤ (gap G S v).card)
    (hX : Star G (S.erase v) v X) (he : X.card = (gap G S v).card + 1)
    (hp : 1 < X.card) (hx : x ∈ X) :
    (fresh G ((S.erase v).erase x) x).card ≤ (gap G S v).card := by
  have hi := independent_star G hn hv hX
  have full (u : V) (hu : u ∈ X) : gap G S u = X.erase u := by
    have sub : X.erase u ⊆ gap G S u := by
      intro y hy
      obtain ⟨hnu,hy'⟩ := mem_erase.mp hy
      exact mem_filter.mpr ⟨mem_of_mem_erase (hX.1 hy'),hnu,hi u hu y hy'⟩
    apply Eq.symm
    apply eq_of_subset_of_card_le sub
    rw [card_erase_of_mem hu,he,Nat.add_sub_cancel]
    exact hmax u (mem_of_mem_erase (hX.1 hu))
  have hz : 0 < (X.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨z,hz'⟩ := card_pos.mp hz
  obtain ⟨hzx,hzX⟩ := mem_erase.mp hz'
  have cover : fresh G ((S.erase v).erase x) x ⊆ (gap G S v).image (G.col x) := by
    intro i hi'
    obtain ⟨y,hy,hxy,hnew,rfl⟩ := (fresh_mem G).mp hi'
    have hy' := mem_of_mem_erase hy
    have hyS := mem_of_mem_erase hy'
    have hout : y ∉ X := fun h => hi x hx y h hxy
    refine mem_image.mpr ⟨y,mem_filter.mpr ⟨hyS,(mem_erase.mp hy').1,?_⟩,rfl⟩
    intro hvy
    have side (u : V) (hu : u ∈ X) : G.adj u y := by
      by_contra h
      have hgap : y ∈ gap G S u := mem_filter.mpr ⟨hyS,fun e => hout (e.symm ▸ hu),h⟩
      rw [full u hu] at hgap
      exact hout (mem_of_mem_erase hgap)
    have force (u : V) (hu : u ∈ X) (hneq : G.col v u ≠ G.col v y) :
        G.col u y = G.col v y := by
      by_contra he'
      obtain ⟨hvu,hfresh⟩ := hX.2.1 u hu
      have hmem : G.col u y ∈ colors G (S.erase v) :=
        (mem_colors G).mpr ⟨u,hX.1 hu,y,hy',side u hu,rfl⟩
      exact hn ⟨v,hv,u,mem_of_mem_erase (hX.1 hu),y,hyS,hvu,hvy,side u hu,hneq,
        fun e => hfresh (e.symm ▸ hmem),Ne.symm he'⟩
    have old : G.col v y ∈ colors G (S.erase v) := by
      by_cases hc : G.col v x = G.col v y
      · have hzv : G.col v z ≠ G.col v y := fun e => hX.2.2 z hzX x hx hzx (e.trans hc.symm)
        exact (mem_colors G).mpr ⟨z,hX.1 hzX,y,hy',side z hzX,force z hzX hzv⟩
      · exact (mem_colors G).mpr ⟨x,hX.1 hx,y,hy',hxy,force x hx hc⟩
    have same (u : V) (hu : u ∈ X) : G.col u y = G.col v y :=
      force u hu (fun e => (hX.2.1 u hu).2 (e.symm ▸ old))
    exact hnew ((mem_colors G).mpr ⟨z,mem_erase.mpr ⟨hzx,hX.1 hzX⟩,y,hy,side z hzX,
      (same z hzX).trans (same x hx).symm⟩)
  exact (card_le_card cover).trans card_image_le

end Pack

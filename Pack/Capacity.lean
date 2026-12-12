import Pack.Cross
import Pack.Deletion

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S W H : Finset V} {v x y : V} {k : ℕ}

/-- A one-centre estimate with an arbitrary lower bound on one-vertex losses. -/
theorem capacity {t : ℤ} {I : Finset ℕ}
    (hn : ¬ Has G S (k+1)) (hv : v ∈ S) (hw : W ⊆ S)
    (hp : Packing G S k H) (nv : v ∉ H) (nw : ¬ H ⊆ W)
    (hi : ∀ y ∈ S, G.adj v y → y ∉ W → G.col v y ∈ I)
    (hs : t ≤ 2*(k : ℤ)+4) (hl : ∀ x ∈ S, t ≤ 2 * (score G S - score G (S.erase x))) :
    2 * (((fresh G W v \ I).card : ℤ) - (gap G S v).card) ≤ 8*k + 4 - t := by
  obtain ⟨Y,hY,hy⟩ := star_select G W v
  let X := Y.filter fun x => G.col v x ∉ I
  have sub : X ⊆ Y := filter_subset _ _
  have hX : Star G W v X :=
    ⟨sub.trans hY.1, fun _ h => hY.2.1 _ (sub h),
      fun _ h _ h' => hY.2.2 _ (sub h) _ (sub h')⟩
  have closed : ∀ a ∈ X, ∀ y ∈ S, G.adj v y → G.col v y = G.col v a → y ∈ W := by
    intro a ha y hy' had he
    by_contra ny
    exact (mem_filter.mp ha).2 (he ▸ hi _ hy' had ny)
  have repr : Y.image (G.col v) = fresh G W v := by
    have inj : Set.InjOn (G.col v) ↑Y := by
      intro a ha b hb e
      by_contra hne
      exact hY.2.2 a ha b hb hne e
    apply eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
      exact (fresh_mem G).mpr ⟨b,hY.1 hb,(hY.2.1 b hb).1,(hY.2.1 b hb).2,rfl⟩
    rw [card_image_of_injOn inj,hy]
  have hcard : (fresh G W v \ I).card ≤ X.card := by
    apply le_trans _ (card_image_le (s := X) (f := G.col v))
    apply card_le_card
    intro c hc
    rw [← repr] at hc
    obtain ⟨mc,nc⟩ := mem_sdiff.mp hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp mc
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,nc⟩,rfl⟩
  by_cases many : 1 < (X \ H).card
  · obtain ⟨x,hx,u,hu,ne⟩ := one_lt_card.mp many
    obtain ⟨mx,nx⟩ := mem_sdiff.mp hx
    obtain ⟨mu,nu⟩ := mem_sdiff.mp hu
    have hsx := hw (hX.1 mx)
    have hsu := hw (hX.1 mu)
    obtain ⟨L,hL,el⟩ := star_select G (S.erase x) x
    obtain ⟨M,hM,em⟩ := star_select G (S.erase u) u
    have h1 := cross G hp hn hv nv hw hX closed mx mu nx nu ne hL
    have h2 := cross G hp hn hv nv hw hX closed mu mx nu nx ne.symm hM
    have h3 := score_erase G hsx
    have h4 := score_erase G hsu
    have h5 := hl x hsx
    have h6 := hl u hsu
    omega
  · have hlt : (X ∩ H).card < H.card := by
      apply card_lt_card
      exact ⟨inter_subset_right, fun hi' => nw (hi'.trans (inter_subset_left.trans hX.1))⟩
    have hsize := pack_size G hp
    have he := card_sdiff_add_card_inter X H
    omega

theorem three_rows {a b c : V} {t : ℤ}
    (hn : ¬ Has G S (k+1)) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ht : Tri G a b c)
    (packs : ∀ v ∈ S, Has G (S.erase v) k)
    (hs : t ≤ 2*(k : ℤ)+4) (hl : ∀ x ∈ S, t ≤ 2 * (score G S - score G (S.erase x))) :
    2 * score G S ≤ 2 * score G (S \ {a,b,c}) + 6 + 3*(8*(k : ℤ)+4-t) := by
  let W := S \ {a,b,c}
  let I := ({G.col a b, G.col a c, G.col b c} : Finset ℕ)
  have hrow (v : V) (hv : v ∈ S) (m : v ∈ ({a,b,c} : Finset V)) :
      2 * (((fresh G W v \ I).card : ℤ) - (gap G S v).card) ≤ 8*k + 4 - t := by
    obtain ⟨H,hp⟩ := packs v hv
    have hp' := enlarge G hp (erase_subset _ _)
    have nv : v ∉ H := fun h => (mem_erase.mp (pack_sub G hp h)).1 rfl
    have nw : ¬ H ⊆ W := by
      intro sub
      have out (z : V) (hz : z ∈ ({a,b,c} : Finset V)) : z ∉ H :=
        fun mh => (mem_sdiff.mp (sub mh)).2 hz
      exact hn ⟨_,hp'.add ha hb hc (out a (by simp)) (out b (by simp)) (out c (by simp)) ht⟩
    refine capacity G hn hv sdiff_subset hp' nv nw ?_ hs hl
    intro y hy had h
    have m' : y ∈ ({a,b,c} : Finset V) := by
      by_contra e
      exact h (mem_sdiff.mpr ⟨hy,e⟩)
    simp only [mem_insert,mem_singleton] at m m'
    rcases m with rfl|rfl|rfl <;> rcases m' with rfl|rfl|rfl
    all_goals first | exact (G.loop _ had).elim | simp [I,G.flip]
  have h1 := hrow a ha (by simp)
  have h2 := hrow b hb (by simp)
  have h3 := hrow c hc (by simp)
  have h4 := triangle_cost G ha hb hc ht W rfl I rfl
  change _ ≤ 2 * score G W + 6 + _
  omega

end Pack

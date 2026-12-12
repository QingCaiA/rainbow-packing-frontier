import Pack.Pairs
import Pack.Capacity

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S W X L H : Finset V} {v x y u : V} {k : ℕ}

-- The zero-block part of the cross count only requires silence at the centre.
private theorem quiet_cross (silent : ¬ ∃ y ∈ S, ∃ z ∈ S, Tri G v y z ∧ G.col v y ∉ colors G (S.erase v))
    (hv : v ∈ S) (hw : W ⊆ S) (hw' : W = S.erase v)
    (hX : Star G W v X)
    (closed : ∀ a ∈ X, ∀ y ∈ S, G.adj v y → G.col v y = G.col v a → y ∈ W)
    (hx : x ∈ X) (hu : u ∈ X) (ne : x ≠ u)
    (hL : Star G (S.erase x) x L) :
    L.card + X.card ≤ (gap G S v).card + (gap G S u).card + 2 := by
  have xs := hw (hX.1 hx)
  have us := hw (hX.1 hu)
  have vx := (hX.2.1 x hx).1
  have vu := (hX.2.1 u hu).1
  have blocked (y : V) (hy : y ∈ S) (ty : Tri G v u y) : False := by
    exact silent ⟨u,us,y,hy,ty,by rw [← hw']; exact (hX.2.1 u hu).2⟩
  let F := L.filter fun y => G.col x y = G.col x v
  have hf : F.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb'
    obtain ⟨ma,ea⟩ := mem_filter.mp ha
    obtain ⟨mb,eb⟩ := mem_filter.mp hb'
    by_contra e
    exact hL.2.2 a ma b mb e (ea.trans eb.symm)
  let Z := (L \ gap G S v) \ F
  have hz (y : V) (h : y ∈ Z) : y ∉ X ∧ y ∈ gap G S u := by
    obtain ⟨j,nf⟩ := mem_sdiff.mp h
    obtain ⟨ml,ng⟩ := mem_sdiff.mp j

    obtain ⟨nyx,ys⟩ := mem_erase.mp (hL.1 ml)
    have bad : G.col x y ≠ G.col x v := fun e => nf (mem_filter.mpr ⟨ml,e⟩)
    have nyv : y ≠ v := by rintro rfl; exact bad rfl
    have vy : G.adj v y := by
      by_contra hh
      exact ng (mem_filter.mpr ⟨ys,nyv,hh⟩)
    have same : G.col v y = G.col v x := by
      by_contra diff
      have freshxy := (hL.2.1 _ ml).2
      have ncol : G.col v y ≠ G.col x y := fun e => freshxy ((mem_colors G).mpr
        ⟨_,mem_erase.mpr ⟨distinct G vx,hv⟩,_,mem_erase.mpr ⟨nyx,ys⟩,vy,e⟩)
      have ncol' : G.col v x ≠ G.col x y := by rw [G.flip v x]; exact bad.symm
      exact silent ⟨x,xs,y,ys,⟨vx,vy,(hL.2.1 _ ml).1,Ne.symm diff,ncol',ncol⟩,by rw [← hw']; exact (hX.2.1 x hx).2⟩
    have out : y ∉ X := fun my => hX.2.2 _ my _ hx nyx same
    have cy : G.col v y ∉ colors G W := by rw [same]; exact (hX.2.1 x hx).2
    have d : G.col v u ≠ G.col v y := by rw [same]; exact hX.2.2 u hu x hx ne.symm
    refine ⟨out,mem_filter.mpr ⟨ys,fun he => out (he.symm ▸ hu),fun adj => ?_⟩⟩
    exact blocked y ys (fresh_join G (hX.1 hu) (closed x hx y ys vy same) vu vy
      (hX.2.1 u hu).2 cy d adj)
  have both : Z ∪ X ⊆ insert u (gap G S u) := by
    intro y hy
    rcases mem_union.mp hy with j | j
    · exact mem_insert_of_mem (hz y j).2
    have m := j
    by_cases e : y = u
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_filter.mpr ⟨hw (hX.1 m),e,fun a => blocked y (hw (hX.1 m)) (star_pair G hX hu m a)⟩)
  have hd : Disjoint Z X := disjoint_left.mpr fun _ h j => (hz _ h).1 j
  have ht := (card_le_card both).trans (card_insert_le _ _)
  rw [card_union_of_disjoint hd] at ht
  have h₁ := le_card_sdiff F (L \ gap G S v)
  have h₂ := le_card_sdiff (gap G S v) L

  change _ ≤ Z.card at h₁
  omega

/-- When every vertex has loss at least two, each lies in a rainbow triangle. -/
theorem active (hv : v ∈ S) (hl : ∀ a ∈ S, 2 ≤ inside G S a) :
    ∃ b ∈ S, ∃ c ∈ S, Tri G v b c ∧ G.col v b ∉ colors G (S.erase v) := by
  by_contra hn
  obtain ⟨X,hX,he⟩ := star_select G (S.erase v) v
  have h1 := hl v hv
  unfold inside at h1
  obtain ⟨x,hx,u,hu,ne⟩ := one_lt_card.mp (show 1 < X.card by omega)
  have xs := mem_of_mem_erase (hX.1 hx)
  have us := mem_of_mem_erase (hX.1 hu)
  have closed : ∀ a ∈ X, ∀ y ∈ S, G.adj v y → G.col v y = G.col v a → y ∈ S.erase v :=
    fun _ _ _ hy ha _ => mem_erase.mpr ⟨(distinct G ha).symm,hy⟩
  obtain ⟨Y,hY,ey⟩ := star_select G (S.erase x) x
  obtain ⟨Z,hZ,ez⟩ := star_select G (S.erase u) u
  have c1 := quiet_cross G hn hv (erase_subset v S) rfl hX closed hx hu ne hY
  have c2 := quiet_cross G hn hv (erase_subset v S) rfl hX closed hu hx ne.symm hZ
  have h2 := hl x xs
  have h3 := hl u us
  unfold inside at h2 h3
  omega

theorem lost_le (hv : v ∈ S) : score G S - score G (S.erase v) ≤ inside G S v := by
  unfold inside
  have := score_erase G hv
  omega

/-- A point outside a maximum packing also bounds the minimum at small orders. -/
theorem coarse {t : ℤ} (hp : Packing G S k H) (hn : ¬Has G S (k+1)) (nv : v ∉ H)
    (hv : v ∈ S) (ht : ∀ a ∈ S, t ≤ inside G S a) : t ≤ 3*k+1 := by
  obtain ⟨X,hX,he⟩ := star_select G (S.erase v) v
  have h1 := ht v hv
  unfold inside at h1
  by_cases h : 1 < (X \ H).card
  · obtain ⟨x,hx,u,hu,ne⟩ := one_lt_card.mp h
    obtain ⟨mx,nx⟩ := mem_sdiff.mp hx
    obtain ⟨mu,nu⟩ := mem_sdiff.mp hu
    have closed : ∀ a ∈ X, ∀ y ∈ S, G.adj v y → G.col v y = G.col v a → y ∈ S.erase v :=
      fun _ _ _ hy ha _ => mem_erase.mpr ⟨(distinct G ha).symm,hy⟩
    obtain ⟨Y,hY,ey⟩ := star_select G (S.erase x) x
    obtain ⟨Z,hZ,ez⟩ := star_select G (S.erase u) u
    have c1 := cross G hp hn hv nv (erase_subset v S) hX closed mx mu nx nu ne hY
    have c2 := cross G hp hn hv nv (erase_subset v S) hX closed mu mx nu nx ne.symm hZ
    have h2 := ht x (mem_of_mem_erase (hX.1 mx))
    have h3 := ht u (mem_of_mem_erase (hX.1 mu))
    unfold inside at h2 h3
    omega
  · have := le_card_sdiff H X
    have := pack_size G hp
    omega

/-- All independent sets in the host have at most r vertices. -/
def Width (S : Finset V) (r : ℕ) : Prop := ∀ I ⊆ S, Indep G I → I.card ≤ r

omit [LinearOrder V] in
theorem width_sub {r : ℕ} (h : Width G S r) (hw : W ⊆ S) : Width G W r :=
  fun _ hsub => h _ (hsub.trans hw)

/-- The pivot saves one internal colour unconditionally, and two when the
loss at the pivot exceeds the independence bound. -/
theorem pivot {r : ℕ} (hr : Width G S r) (hv : v ∈ S) (hl : ∀ a ∈ S, 2 ≤ inside G S a) :
    ∃ b ∈ S, ∃ c ∈ S, Tri G v b c ∧ G.col v b ∉ colors G (S.erase v) ∧
      ((r : ℤ) < inside G S v → G.col v c ∉ colors G (S.erase v)) := by
  by_cases e : (r : ℤ) < inside G S v
  · obtain ⟨X,hX,he⟩ := star_select G (S.erase v) v
    have ex : ∃ b ∈ X, ∃ c ∈ X, G.adj b c := by
      by_contra h
      have hi : Indep G X := fun b hb c hc hbc => h ⟨b,hb,c,hc,hbc⟩
      have := hr X (hX.1.trans (erase_subset v S)) hi
      unfold inside at e
      omega
    obtain ⟨b,hb,c,hc,hbc⟩ := ex
    exact ⟨b,mem_of_mem_erase (hX.1 hb),c,mem_of_mem_erase (hX.1 hc),
      star_pair G hX hb hc hbc,(hX.2.1 b hb).2,fun _ => (hX.2.1 c hc).2⟩
  obtain ⟨b,hb,c,hc,ht,hb'⟩ := active G hv hl
  exact ⟨b,hb,c,hc,ht,hb',fun h => (e h).elim⟩

theorem lost_eq (hv : v ∈ S) : score G S - score G (S.erase v) = inside G S v := by
  refine le_antisymm (lost_le G hv) ?_
  have sub : colors G (S.erase v) ∪ fresh G (S.erase v) v ⊆ colors G S := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨a,ha,b,hb,hab,e⟩ := (mem_colors G).mp h
      exact (mem_colors G).mpr ⟨a,mem_of_mem_erase ha,b,mem_of_mem_erase hb,hab,e⟩
    obtain ⟨a,ha,hva,_,e⟩ := (fresh_mem G).mp h
    exact (mem_colors G).mpr ⟨v,hv,a,mem_of_mem_erase ha,hva,e⟩
  have dis : Disjoint (colors G (S.erase v)) (fresh G (S.erase v) v) := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨a,_,_,h,rfl⟩ := (fresh_mem G).mp hi'
    exact h hi
  have := card_le_card sub
  rw [card_union_of_disjoint dis] at this
  have := holes_erase G hv
  unfold inside score
  omega

end Pack

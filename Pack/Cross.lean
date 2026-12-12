import Pack.Exchange
import Pack.Stars

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S W H : Finset V} {v x y : V} {k : ℕ}

variable {X L : Finset V} {u : V}

/-- Two different spokes to W with fresh colours make a triangle
whenever their endpoints are joined, including unselected endpoints. -/
theorem fresh_join (hx : x ∈ W) (hy : y ∈ W)
    (ax : G.adj v x) (ay : G.adj v y)
    (cx : G.col v x ∉ colors G W) (cy : G.col v y ∉ colors G W)
    (ne : G.col v x ≠ G.col v y) (a : G.adj x y) : Tri G v x y := by
  have hc : G.col x y ∈ colors G W := (mem_colors G).mpr ⟨_,hx,_,hy,a,rfl⟩
  exact ⟨ax,ay,a,ne,fun e => cx (e.symm ▸ hc),fun e => cy (e.symm ▸ hc)⟩

/-- Charge the uncovered endpoints of a second star to holes at the
centre or at the *other* uncovered leaf of the first star. -/
theorem cross (hp : Packing G S k H) (hn : ¬ Has G S (k+1))
    (hv : v ∈ S) (hvh : v ∉ H) (hw : W ⊆ S)
    (hX : Star G W v X)
    (closed : ∀ a ∈ X, ∀ y ∈ S, G.adj v y → G.col v y = G.col v a → y ∈ W)
    (hx : x ∈ X) (hu : u ∈ X) (nx : x ∉ H) (nu : u ∉ H) (ne : x ≠ u)
    (hL : Star G (S.erase x) x L) :
    L.card + X.card ≤ 4*k + (gap G S v).card + (gap G S u).card + 2 := by
  have xs := hw (hX.1 hx)
  have us := hw (hX.1 hu)
  have vx := (hX.2.1 x hx).1
  have vu := (hX.2.1 u hu).1
  have blocked (y : V) (hy : y ∈ S) (ty : Tri G v u y) : y ∈ H := by
    by_contra ny
    exact hn ⟨_, hp.add hv us hy hvh nu ny ty⟩
  let B := X.filter (G.adj u)
  have hb : ∀ b ∈ B, Tri G v u b := by
    intro b h
    exact star_pair G hX hu (mem_filter.mp h).1 (mem_filter.mp h).2
  have bh : B ⊆ H := fun b h => blocked b (hw (hX.1 (mem_filter.mp h).1)) (hb b h)
  have h4 := exchange G hp hn hv xs us hvh nx nu (distinct G vx) (distinct G vu) ne
    (A := L) (fun _ ha _ hb _adj => star_pair G hL ha hb _adj) hb
  rw [inter_eq_left.mpr bh] at h4
  let F := L.filter fun y => G.col x y = G.col x v
  have hf : F.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb'
    obtain ⟨ma,ea⟩ := mem_filter.mp ha
    obtain ⟨mb,eb⟩ := mem_filter.mp hb'
    by_contra e
    exact hL.2.2 a ma b mb e (ea.trans eb.symm)
  let Z := ((L \ H) \ gap G S v) \ F
  have hz (y : V) (h : y ∈ Z) : y ∉ X ∧ y ∈ gap G S u := by
    obtain ⟨j,nf⟩ := mem_sdiff.mp h
    obtain ⟨j',ng⟩ := mem_sdiff.mp j
    obtain ⟨ml,ny⟩ := mem_sdiff.mp j'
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
      exact hn ⟨_,hp.add hv xs ys hvh nx ny ⟨vx,vy,(hL.2.1 _ ml).1,Ne.symm diff,ncol',ncol⟩⟩
    have out : y ∉ X := fun my => hX.2.2 _ my _ hx nyx same
    have cy : G.col v y ∉ colors G W := by rw [same]; exact (hX.2.1 x hx).2
    have d : G.col v u ≠ G.col v y := by rw [same]; exact hX.2.2 u hu x hx ne.symm
    refine ⟨out,mem_filter.mpr ⟨ys,fun he => out (he.symm ▸ hu),fun adj => ny ?_⟩⟩
    exact blocked y ys (fresh_join G (hX.1 hu) (closed x hx y ys vy same) vu vy
      (hX.2.1 u hu).2 cy d adj)
  have both : Z ∪ (X \ B) ⊆ insert u (gap G S u) := by
    intro y hy
    rcases mem_union.mp hy with j | j
    · exact mem_insert_of_mem (hz y j).2
    obtain ⟨m,nb⟩ := mem_sdiff.mp j
    by_cases e : y = u
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_filter.mpr ⟨hw (hX.1 m),e,fun a => nb (mem_filter.mpr ⟨m,a⟩)⟩)
  have hd : Disjoint Z (X \ B) := disjoint_left.mpr fun _ h j => (hz _ h).1 (mem_sdiff.mp j).1
  have ht := (card_le_card both).trans (card_insert_le _ _)
  rw [card_union_of_disjoint hd,card_sdiff (show B ⊆ X from filter_subset _ _)] at ht
  have h₁ := le_card_sdiff F ((L \ H) \ gap G S v)
  have h₂ := le_card_sdiff (gap G S v) (L \ H)
  have h₃ := card_sdiff_add_card_inter L H
  change _ ≤ Z.card at h₁
  omega

end Pack

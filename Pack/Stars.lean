import Pack.Holes

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S W H : Finset V} {v x y : V} {k : ℕ}

noncomputable def fresh (W : Finset V) (v : V) : Finset ℕ :=
  (W.filter fun y => G.adj v y ∧ G.col v y ∉ colors G W).image (G.col v)

def Star (W : Finset V) (v : V) (X : Finset V) : Prop :=
  X ⊆ W ∧ (∀ x ∈ X, G.adj v x ∧ G.col v x ∉ colors G W) ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.col v x ≠ G.col v y

theorem fresh_mem {c : ℕ} :
    c ∈ fresh G W v ↔ ∃ y ∈ W, G.adj v y ∧ G.col v y ∉ colors G W ∧ G.col v y = c := by
  simp only [fresh,mem_image,mem_filter]
  constructor
  · rintro ⟨a,⟨ha,hb,hc⟩,hd⟩
    exact ⟨a,ha,hb,hc,hd⟩
  · rintro ⟨a,ha,hb,hc,hd⟩
    exact ⟨a,⟨ha,hb,hc⟩,hd⟩

theorem star_select (W : Finset V) (v : V) :
    ∃ X, Star G W v X ∧ X.card = (fresh G W v).card := by
  let D := fresh G W v
  have h (c : ↥D) := (fresh_mem G).mp c.property
  let f (c : ↥D) := (h c).choose
  have hf (c : ↥D) : f c ∈ W ∧ G.adj v (f c) ∧ G.col v (f c) ∉ colors G W ∧
      G.col v (f c) = c.val := (h c).choose_spec
  have hi : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    rw [← (hf a).2.2.2, e, (hf b).2.2.2]
  refine ⟨D.attach.image f,⟨?_,?_,?_⟩, ?_⟩
  · intro a ha
    obtain ⟨c,_,rfl⟩ := mem_image.mp ha
    exact (hf c).1
  · intro a ha
    obtain ⟨c,_,rfl⟩ := mem_image.mp ha
    exact ⟨(hf c).2.1,(hf c).2.2.1⟩
  · intro a ha b hb ne e
    obtain ⟨c,_,rfl⟩ := mem_image.mp ha
    obtain ⟨d,_,rfl⟩ := mem_image.mp hb
    rw [(hf c).2.2.2,(hf d).2.2.2] at e
    exact ne (congrArg f (Subtype.ext e))
  · rw [card_image_of_injective _ hi, card_attach]

theorem star_pair {X : Finset V} (h : Star G W v X) (hx : x ∈ X) (hy : y ∈ X)
    (ha : G.adj x y) : Tri G v x y := by
  have hc : G.col x y ∈ colors G W := (mem_colors G).mpr ⟨_,h.1 hx,_,h.1 hy,ha,rfl⟩
  exact ⟨(h.2.1 x hx).1,(h.2.1 y hy).1,ha,h.2.2 _ hx _ hy (distinct G ha),
    fun e => (h.2.1 x hx).2 (e.symm ▸ hc),fun e => (h.2.1 y hy).2 (e.symm ▸ hc)⟩

theorem score_erase (hv : v ∈ S) :
    score G S ≤ score G (S.erase v) + (fresh G (S.erase v) v).card - (gap G S v).card := by
  have sub : colors G S ⊆ colors G (S.erase v) ∪ fresh G (S.erase v) v := by
    intro c hc
    by_cases h : c ∈ colors G (S.erase v)
    · exact mem_union_left _ h
    refine mem_union_right _ ((fresh_mem G).mpr ?_)
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := (mem_colors G).mp hc
    by_cases hv' : a = v
    · subst a
      exact ⟨b, mem_erase.mpr ⟨(distinct G hab).symm,hb⟩, hab,h,rfl⟩
    by_cases hv'' : b = v
    · subst b
      rw [G.flip] at h
      exact ⟨a,mem_erase.mpr ⟨hv',ha⟩,G.symm hab,h,G.flip _ _⟩
    exact (h ((mem_colors G).mpr ⟨a,mem_erase.mpr ⟨hv',ha⟩,b,mem_erase.mpr ⟨hv'',hb⟩,hab,rfl⟩)).elim
  have h := (card_le_card sub).trans (card_union_le _ _)
  have hq := holes_erase G hv
  unfold score
  omega

theorem erase_cost (hv : v ∈ S) :
    score G S ≤ score G (S.erase v) + (S.card : ℤ) - 1 := by
  obtain ⟨_,hh,hc⟩ := star_select G (S.erase v) v
  have h := card_le_card hh.1
  rw [card_erase_of_mem hv] at h
  have hp := card_pos.mpr ⟨v,hv⟩
  have := score_erase G hv
  omega

theorem pack_size (hp : Packing G S k H) : H.card = 3*k := by
  induction hp with
  | nil => simp
  | @add m H x y z hp _ _ _ nx ny nz ht ih =>
    have hn : x ∉ insert y (insert z H) := by
      simp [distinct G ht.1,distinct G ht.2.1,nx]
    have hny : y ∉ insert z H := by simp [distinct G ht.2.2.1,ny]
    rw [card_insert_of_not_mem hn,card_insert_of_not_mem hny,card_insert_of_not_mem nz,ih]
    omega

theorem pack_sub (hp : Packing G S k H) : H ⊆ S := by
  induction hp with
  | nil => exact empty_subset _
  | add _ hx hy hz _ _ _ _ ih => exact insert_subset hx (insert_subset hy (insert_subset hz ih))

theorem enlarge (hp : Packing G W k H) (h : W ⊆ S) : Packing G S k H := by
  induction hp with
  | nil => exact .nil _
  | add _ hx hy hz nx ny nz ht ih => exact .add ih (h hx) (h hy) (h hz) nx ny nz ht

end Pack

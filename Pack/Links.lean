import Pack.Pivot
import Pack.Four

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S H U : Finset V} {k : ℕ} {t : ℤ}

/-- Rows of representatives on the packing. A shared target and a joined
pair of roots make a rainbow triangle because the colours are absent on U. -/
theorem links (hs : U = S \ H) :
    ∃ A : V → Finset V,
      (∀ x ∈ U, inside G S x ≤ inside G U x + (A x ∩ H).card) ∧
      (∀ x ∈ U, ∀ a ∈ A x, ∀ b ∈ A x, G.adj a b → Tri G x a b) ∧
      (∀ x ∈ U, ∀ y ∈ U, G.adj x y → ∀ a ∈ A x, a ∈ A y → Tri G x y a) := by
  have ex (x : V) := star_select G (S.erase x) x
  let X (x : V) := (ex x).choose
  have star (x : V) : Star G (S.erase x) x (X x) := (ex x).choose_spec.1
  let A (x : V) := (X x).filter fun a => G.col x a ∉ colors G U
  have m (x : V) {a : V} (ha : a ∈ A x) : a ∈ X x := (mem_filter.mp ha).1
  have us : U ⊆ S := hs ▸ sdiff_subset
  refine ⟨A,?_,?_,?_⟩
  · intro x hx
    let Y := X x \ (A x ∩ H)
    have sub : Y.image (G.col x) ⊆ fresh G (U.erase x) x := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      obtain ⟨hax,hna⟩ := mem_sdiff.mp ha
      obtain ⟨had,hn⟩ := (star x).2.1 a hax
      have hmem : G.col x a ∈ colors G U := by
        by_contra h
        have na : a ∉ H := fun e => hna (mem_inter.mpr ⟨mem_filter.mpr ⟨hax,h⟩,e⟩)
        have au : a ∈ U := by
          rw [hs]
          exact mem_sdiff.mpr ⟨mem_of_mem_erase ((star x).1 hax),na⟩
        exact h ((mem_colors G).mpr ⟨x,hx,a,au,had,rfl⟩)
      have nu : G.col x a ∉ colors G (U.erase x) := by
        intro h
        obtain ⟨p,hp,q,hq,hpq,e⟩ := (mem_colors G).mp h
        exact hn ((mem_colors G).mpr
          ⟨p,erase_subset_erase x us hp,q,erase_subset_erase x us hq,hpq,e⟩)
      have witness : ∃ b ∈ U, G.adj x b ∧ G.col x b = G.col x a := by
        obtain ⟨p,hp,q,hq,hpq,e⟩ := (mem_colors G).mp hmem
        by_cases ep : p = x
        · subst p; exact ⟨q,hq,hpq,e⟩
        by_cases eq : q = x
        · subst q; exact ⟨p,hp,G.symm hpq,(G.flip _ _).trans e⟩
        exact (nu ((mem_colors G).mpr
          ⟨p,mem_erase.mpr ⟨ep,hp⟩,q,mem_erase.mpr ⟨eq,hq⟩,hpq,e⟩)).elim
      obtain ⟨b,hb,adj,e⟩ := witness
      exact (fresh_mem G).mpr ⟨b,mem_erase.mpr ⟨(distinct G adj).symm,hb⟩,adj,
        by rw [e]; exact nu,e⟩
    have inj : Set.InjOn (G.col x) ↑Y := by
      intro a ha b hb e
      by_contra ne
      exact (star x).2.2 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 ne e
    have c := card_le_card sub
    rw [card_image_of_injOn inj] at c
    have h1 : (X x).card = (fresh G (S.erase x) x).card := (ex x).choose_spec.2
    have h2 : (X x).card - (A x ∩ H).card ≤ Y.card := le_card_sdiff _ _
    have hg : gap G U x ⊆ gap G S x :=
      fun _ h => mem_filter.mpr ⟨us (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    have h3 := card_le_card hg
    unfold inside
    omega
  · intro x _ a ha b hb had
    exact star_pair G (star x) (m x ha) (m x hb) had
  · intro x hx y hy had a ax ay
    have cxy : G.col x y ∈ colors G U := (mem_colors G).mpr ⟨x,hx,y,hy,had,rfl⟩
    have cx := (star x).2.1 a (m x ax)
    have cy := (star y).2.1 a (m y ay)
    refine ⟨had,cx.1,cy.1,fun e => (mem_filter.mp ax).2 (e ▸ cxy),
      fun e => (mem_filter.mp ay).2 (e ▸ cxy),?_⟩
    intro e
    exact cx.2 ((mem_colors G).mpr ⟨y,mem_erase.mpr ⟨(distinct G had).symm,us hy⟩,
      a,(star x).1 (m x ax),cy.1,e.symm⟩)

theorem rest_quiet (hp : Packing G S k H) (hn : ¬ Has G S (k+1)) : Quiet G (S \ H) := by
  rintro ⟨x,hx,y,hy,z,hz,ht⟩
  have h := mem_sdiff.mp hx
  have j := mem_sdiff.mp hy
  have l := mem_sdiff.mp hz
  exact hn ⟨_,hp.add h.1 j.1 l.1 h.2 j.2 l.2 ht⟩

theorem two_pair_bound (hp : Packing G S k H) (hn : ¬ Has G S (k+1))
    (hsize : 4*k+3 ≤ S.card) (hl : ∀ a ∈ S, t ≤ inside G S a) : t ≤ 2*k+2 := by
  let U := S \ H
  have hu : k+3 ≤ U.card := by
    have := pack_size G hp
    have := le_card_sdiff H S
    unfold U
    omega
  obtain ⟨A,loss,row,pair⟩ := links G (show U = S \ H from rfl)
  have sub : U ⊆ S := sdiff_subset
  have cost (x : V) (hx : x ∈ U) := (hl x (sub hx)).trans (loss x hx)
  rcases two_edges G (U := U) (rest_quiet G hp hn) hu with ⟨x,hx,cheap⟩|⟨x,hx,y,hy,z,hz,w,hw,
      xy,zw,xz,xw,yz,yw,small⟩
  · have := cost x hx
    have := card_le_card (inter_subset_right : A x ∩ H ⊆ H)
    have := pack_size G hp
    omega
  have bd := four_rows G hp hn (sub hx) (sub hy) (sub hz) (sub hw)
    (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).2 (mem_sdiff.mp hz).2 (mem_sdiff.mp hw).2
    xz xw yz yw (row x hx) (row y hy) (row z hz) (row w hw)
    (pair x hx y hy xy) (pair z hz w hw zw)
  have := cost x hx
  have := cost y hy
  have := cost z hz
  have := cost w hw
  omega

end Pack

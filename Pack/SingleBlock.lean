import Pack.Packing

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V]

private lemma common_target {H A B : Finset V} (hs : H.card = 3)
    (ha : 2 ≤ (A ∩ H).card) (hb : 2 ≤ (B ∩ H).card) :
    ∃ a ∈ H, a ∈ A ∧ a ∈ B := by
  have sub : (A ∩ H) ∪ (B ∩ H) ⊆ H := union_subset inter_subset_right inter_subset_right
  have h₁ := card_le_card sub
  have h₂ := card_union_add_card_inter (A ∩ H) (B ∩ H)
  obtain ⟨a,h⟩ := card_pos.mp (show 0 < ((A ∩ H) ∩ (B ∩ H)).card by omega)
  obtain ⟨u,v⟩ := mem_inter.mp h
  exact ⟨a,(mem_inter.mp u).2,(mem_inter.mp u).1,(mem_inter.mp v).1⟩

private lemma triple_repeat {H : Finset V} {u v w : V} (h : H.card ≤ 2)
    (hu : u ∈ H) (hv : v ∈ H) (hw : w ∈ H) : u = v ∨ u = w ∨ v = w := by
  by_contra bad
  simp only [not_or] at bad
  have sub : ({u,v,w} : Finset V) ⊆ H :=
    insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hw))
  have sz := (card_le_card sub).trans h
  simp [bad.1,bad.2.1,bad.2.2] at sz

/-- Four uncovered vertices suffice in a complete host. Each needs two
targets in the unique packed triangle if the minimum loss is at least three. -/
theorem single_block (G : Graph V) {S H : Finset V} {t : ℤ}
    (hg : Complete G S) (hp : Packing G S 1 H) (hn : ¬Has G S 2) (hs : 7 ≤ S.card)
    (hl : ∀ x ∈ S, t ≤ inside G S x) : t ≤ 2 := by
  by_contra high
  let U := S \ H
  have sub : U ⊆ S := sdiff_subset
  have hH : H.card = 3 := pack_size G hp
  have hU : 4 ≤ U.card := by
    have := le_card_sdiff H S
    unfold U
    omega
  obtain ⟨A,loss,_,pair⟩ := links G (show U = S \ H from rfl)
  have many (x : V) (hx : x ∈ U) : 2 ≤ (A x ∩ H).card := by
    obtain ⟨X,hX,e⟩ := star_select G (U.erase x) x
    have hi := independent_star G (rest_quiet G hp hn) hx hX
    have sz := complete_width G hg X (hX.1.trans ((erase_subset x U).trans sub)) hi
    have hh := (hl x (sub hx)).trans (loss x hx)
    unfold inside at hh
    omega
  have same (x y z w : V) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hw : w ∈ U)
      (xy : x ≠ y) (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w)
      (a b : V) (ha : a ∈ H) (hb : b ∈ H)
      (ax : a ∈ A x) (ay : a ∈ A y) (bz : b ∈ A z) (bw : b ∈ A w) : a = b := by
    by_contra ab
    have off (p : V) (pu : p ∈ U) (q : V) (qh : q ∈ H) : p ≠ q :=
      fun e => (mem_sdiff.mp pu).2 (e.symm ▸ qh)
    have h₁ := pair x hx y hy (hg x (sub hx) y (sub hy) xy) a ax ay
    have h₂ := pair z hz w hw (hg z (sub hz) w (sub hw) zw) b bz bw
    have p := (Packing.nil (G := G) S).add (sub hx) (sub hy) (pack_sub G hp ha)
      (by simp) (by simp) (by simp) h₁
    exact hn ⟨_,p.add (sub hz) (sub hw) (pack_sub G hp hb)
      (by simp [xz.symm,yz.symm,off z hz a ha]) (by simp [xw.symm,yw.symm,off w hw a ha])
      (by simp [(off x hx b hb).symm,(off y hy b hb).symm,Ne.symm ab]) h₂⟩
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < U.card by omega)
  have hxy : y ∈ U.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
  obtain ⟨z,hz,w,hw,zw⟩ := one_lt_card.mp (show 1 < ((U.erase x).erase y).card by
    rw [card_erase_of_mem hxy,card_erase_of_mem hx]
    omega)
  simp only [mem_erase] at hz hw
  obtain ⟨zy,zx,hz⟩ := hz
  obtain ⟨wy,wx,hw⟩ := hw
  obtain ⟨a,ha,ax,ay⟩ := common_target hH (many x hx) (many y hy)
  obtain ⟨b,hb,bz,bw⟩ := common_target hH (many z hz) (many w hw)
  have ab := same x y z w hx hy hz hw xy zx.symm wx.symm zy.symm wy.symm zw
    a b ha hb ax ay bz bw
  subst b
  have other (p : V) (h : p ∈ U) : ∃ u ∈ H.erase a, u ∈ A p := by
    have := many p h
    have h' := le_card_sdiff ({a} : Finset V) (A p ∩ H)
    rw [card_singleton,sdiff_singleton_eq_erase] at h'
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((A p ∩ H).erase a).card by omega)
    obtain ⟨ne,mem⟩ := mem_erase.mp hu
    exact ⟨u,mem_erase.mpr ⟨ne,(mem_inter.mp mem).2⟩,(mem_inter.mp mem).1⟩
  obtain ⟨u,hu,xu⟩ := other x hx
  obtain ⟨v,hv,yv⟩ := other y hy
  obtain ⟨s,hs',zs⟩ := other z hz
  have rem : (H.erase a).card ≤ 2 := by rw [card_erase_of_mem ha,hH]
  rcases triple_repeat rem hu hv hs' with eq|eq|eq
  · subst v
    exact (mem_erase.mp hu).1 (same x y z w hx hy hz hw xy zx.symm wx.symm zy.symm
      wy.symm zw u a (mem_of_mem_erase hu) ha xu yv bz bw)
  · subst s
    exact (mem_erase.mp hu).1 (same x z y w hx hz hy hw zx.symm xy wx.symm zy zw
      wy.symm u a (mem_of_mem_erase hu) ha xu zs ay bw)
  · subst s
    exact (mem_erase.mp hv).1 (same y z x w hy hz hx hw zy.symm xy.symm wy.symm zx zw
      wx.symm v a (mem_of_mem_erase hv) ha yv zs ax bw)

end Pack

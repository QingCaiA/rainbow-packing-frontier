import Pack.Packing

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S U : Finset V} {a b c : V}

/- A row using three colours absent inside U can use any two vertices of U.
Consequently, in each column the two remaining entries together contribute
at most one colour other than that of the edge between the two rows. -/
private theorem fullSix (hg : Complete G S) (hs : S.card = 6) (hn : ¬ Has G S 2)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : G.adj a b) (hac : G.adj a c) (hbc : G.adj b c)
    (he : U = S \ {a,b,c}) (hu : U.card = 3) (hcU : (colors G U).card ≤ 2)
    (hfull : 3 ≤ (fresh G U a).card) : (colors G S).card ≤ 11 := by
  have sub : U ⊆ S := by rw [he]; exact sdiff_subset
  have away (u : V) (h : u ∈ U) : u ≠ a ∧ u ≠ b ∧ u ≠ c := by
    rw [he] at h
    simpa only [mem_insert,mem_singleton,not_or] using (mem_sdiff.mp h).2
  obtain ⟨X,hX,hsize⟩ := star_select G U a
  have eq := eq_of_subset_of_card_le hX.1 (by omega)
  subst X
  have silent (v : V) (hv : v ∈ U) : ¬Tri G b c v := by
    intro ht
    have h : 1 < (U.erase v).card := by rw [card_erase_of_mem hv,hu]; decide
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp h
    obtain ⟨xv,ux⟩ := mem_erase.mp hx
    obtain ⟨yv,uy⟩ := mem_erase.mp hy
    have sx := sub ux
    have sy := sub uy
    have hp := (Packing.nil (G := G) S).add hb hc (sub hv)
      (by simp) (by simp) (by simp) ht
    have na : a ∉ insert b (insert c (insert v (∅ : Finset V))) := by
      simp [distinct G hab,distinct G hac, Ne.symm (away _ hv).1]
    exact hn ⟨_,hp.add ha sx sy na
      (by simp [(away _ ux).2.1,(away _ ux).2.2,xv])
      (by simp [(away _ uy).2.1,(away _ uy).2.2,yv])
      (star_pair G hX ux uy (hg _ sx _ sy xy))⟩
  let f (v : V) := if G.col b v = G.col b c then G.col c v else G.col b v
  let D := insert (G.col b c) (colors G U ∪ U.image f)
  have old : G.col b c ∈ D := mem_insert_self _ _
  have rows (v : V) (hv : v ∈ U) : G.col b v ∈ D ∧ G.col c v ∈ D := by
    have mf : f v ∈ D := mem_insert_of_mem (mem_union_right _ (mem_image_of_mem f hv))
    by_cases h : G.col b v = G.col b c
    · rw [show f v = G.col c v by simp [f,h]] at mf
      exact ⟨h.symm ▸ old,mf⟩
    rw [show f v = G.col b v by simp [f,h]] at mf
    refine ⟨mf,?_⟩
    by_contra bad
    exact silent v hv ⟨hbc,hg _ hb _ (sub hv) (away _ hv).2.1.symm,
      hg _ hc _ (sub hv) (away _ hv).2.2.symm,Ne.symm h,
      fun e => bad (e ▸ old),fun e => bad (e ▸ mf)⟩
  have casesOf (v : V) (hv : v ∈ S.erase a) (nv : v ∉ U) : v = b ∨ v = c := by
    rw [he] at nv
    obtain ⟨ne,h⟩ := mem_erase.mp hv
    by_contra nh
    apply nv
    refine mem_sdiff.mpr ⟨h,?_⟩
    simp only [mem_insert,mem_singleton]
    exact fun test => nh (test.resolve_left ne)
  have side (v w : V) (hv : v ∈ S.erase a) (hw : w ∈ S.erase a)
      (nv : v ∉ U) (adj : G.adj v w) : G.col v w ∈ D := by
    by_cases uw : w ∈ U
    · rcases casesOf _ hv nv with rfl|rfl
      · exact (rows w uw).1
      · exact (rows w uw).2
    rcases casesOf _ hv nv with rfl|rfl <;> rcases casesOf _ hw uw with rfl|rfl
    all_goals first | exact (G.loop _ adj).elim | exact old | rw [G.flip]; exact old
  have cover : colors G (S.erase a) ⊆ D := by
    intro i hi
    obtain ⟨v,hv,w,hw,adj,rfl⟩ := (mem_colors G).mp hi
    by_cases uv : v ∈ U
    · by_cases uw : w ∈ U
      · exact mem_insert_of_mem (mem_union_left _ ((mem_colors G).mpr ⟨v,uv,w,uw,adj,rfl⟩))
      · rw [G.flip]; exact side _ _ hw hv uw (G.symm adj)
    exact side _ _ hv hw uv adj
  have h₁ := (card_le_card cover).trans (card_insert_le _ _)
  have h₂ := card_union_le (colors G U) (U.image f)
  have h₃ : (U.image f).card ≤ U.card := card_image_le
  have h₄ := erase_cost G ha
  unfold score at h₄
  have := no_holes G hg
  omega

/-- Six-vertex base case for two disjoint, individually rainbow triangles. -/
theorem six (hg : Complete G S) (hs : S.card = 6) (hn : ¬ Has G S 2) :
    (colors G S).card ≤ 11 := by
  have holesS := no_holes G hg
  by_cases hex : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Tri G a b c
  case neg =>
    have := single G (card_pos.mp (by omega)) hex
    unfold score at this
    omega
  obtain ⟨a,ha,b,hb,c,hc,ht⟩ := hex
  let U := S \ {a,b,c}
  obtain ⟨sub,he,hquiet⟩ := remove_three G ha hb hc ht (k := 1) hn
  have hu : U.card = 3 := by unfold U; omega
  have hU : Complete G U := fun _ hx _ hy => hg _ (sub.1 hx) _ (sub.1 hy)
  have holesU := no_holes G hU
  have hu' : ¬Has G U 1 := hquiet
  have hsingle := single G (card_pos.mp (show 0 < U.card by omega)) (quiet_of_no_one G hu')
  have bound : (colors G U).card ≤ 2 := by unfold score at hsingle; omega
  by_cases fa : 3 ≤ (fresh G U a).card
  · exact fullSix G hg hs hn ha hb hc ht.1 ht.2.1 ht.2.2.1 rfl hu bound fa
  by_cases fb : 3 ≤ (fresh G U b).card
  · exact fullSix G hg hs hn hb ha hc (G.symm ht.1) ht.2.2.1 ht.2.1
      (by unfold U; rw [insert_comm a b]) hu bound fb
  by_cases fc : 3 ≤ (fresh G U c).card
  · exact fullSix G hg hs hn hc ha hb (G.symm ht.2.1) (G.symm ht.2.2.1) ht.1
      (by ext i; simp only [U,mem_sdiff,mem_insert,mem_singleton]; tauto) hu bound fc
  let I : Finset ℕ := {G.col a b,G.col a c,G.col b c}
  have h₁ := triangle_cost G ha hb hc ht U rfl I rfl
  have ha' : (fresh G U a \ I).card ≤ (fresh G U a).card := card_le_card sdiff_subset
  have hb' : (fresh G U b \ I).card ≤ (fresh G U b).card := card_le_card sdiff_subset
  have hc' : (fresh G U c \ I).card ≤ (fresh G U c).card := card_le_card sdiff_subset
  unfold score at h₁
  omega

end Pack

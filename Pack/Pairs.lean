import Pack.Defect
import Pack.Cross

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {U : Finset V} {x y : V}

/-- Fresh colours minus missing neighbours, both measured on the given set. -/
noncomputable def inside (U : Finset V) (x : V) : ℤ :=
  ((fresh G (U.erase x) x).card : ℤ) - (gap G U x).card

/-- Deleting a vertex removes at most one representative from a surviving row. -/
theorem inside_erase (U : Finset V) (x y : V) :
    inside G U x ≤ inside G (U.erase y) x + 1 := by
  have sub : (U.erase y).erase x ⊆ U.erase x := by
    intro a ha
    obtain ⟨n,h⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨n,mem_of_mem_erase h⟩
  have cov : fresh G (U.erase x) x ⊆ insert (G.col x y) (fresh G ((U.erase y).erase x) x) := by
    intro c hc
    obtain ⟨a,ha,hxa,hc',rfl⟩ := (fresh_mem G).mp hc
    by_cases e : a = y
    · subst a
      exact mem_insert_self _ _
    obtain ⟨n,h⟩ := mem_erase.mp ha
    refine mem_insert_of_mem ((fresh_mem G).mpr
      ⟨a,mem_erase.mpr ⟨n,mem_erase.mpr ⟨e,h⟩⟩,hxa,?_,rfl⟩)
    intro hm
    obtain ⟨u,hu,v,hv,huv,he⟩ := (mem_colors G).mp hm
    exact hc' ((mem_colors G).mpr ⟨u,sub hu,v,sub hv,huv,he⟩)
  have mg : gap G (U.erase y) x ⊆ gap G U x := by
    intro a ha
    exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have := (card_le_card cov).trans (card_insert_le _ _)
  have := card_le_card mg
  unfold inside
  omega

/-- In a quiet graph some edge has combined loss at most two, unless there
is an isolated vertex. -/
theorem one_edge (hq : Quiet G U) (hu : U.Nonempty) :
    (∃ x ∈ U, inside G U x ≤ 1 - (U.card : ℤ)) ∨
    ∃ x ∈ U, ∃ y ∈ U, G.adj x y ∧ inside G U x + inside G U y ≤ 2 := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image U (fun v => (gap G U v).card) hu
  obtain ⟨X,hX,he⟩ := star_select G (U.erase x) x
  by_cases hexy : ∃ y ∈ U, G.adj x y
  case neg =>
    left
    have eg : gap G U x = U.erase x := by
      ext y
      simp only [gap,mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,fun a => hexy ⟨y,h.2,a⟩⟩⟩
    have ex : X = ∅ := eq_empty_of_forall_not_mem fun y h =>
      hexy ⟨y,mem_of_mem_erase (hX.1 h),(hX.2.1 y h).1⟩
    refine ⟨x,hx,?_⟩
    rw [ex,card_empty] at he
    unfold inside
    rw [eg,card_erase_of_mem hx]
    omega
  right
  by_cases hsize : X.card ≤ 1
  · obtain ⟨y,hy,ha⟩ := hexy
    obtain ⟨Y,hY,hyc⟩ := star_select G (U.erase y) y
    have hyb : Y.card ≤ (gap G U x).card + 1 := by
      rcases Y.eq_empty_or_nonempty with e|⟨z,hz⟩
      · simp [e]
      have sub := hY.1.trans (erase_subset y U)
      exact (independent_gap G sub (independent_star G hq hy hY) hz).trans
        (Nat.add_le_add_right (hmax z (sub hz)) 1)
    exact ⟨x,hx,y,hy,ha,by unfold inside; omega⟩
  have hp : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨y,hy,hymax⟩ := exists_max_image X (fun v => (gap G U v).card) hp
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (X.erase y).card by
    rw [card_erase_of_mem hy]
    omega)
  obtain ⟨hne,hz'⟩ := mem_erase.mp hz
  obtain ⟨Y,hY,hyc⟩ := star_select G (U.erase y) y
  have hno : ¬Has G U (0+1) := by
    rintro ⟨H,hH⟩
    cases hH with
    | add _ ha hb hc _ _ _ ht => exact hq ⟨_,ha,_,hb,_,hc,ht⟩
  have closed : ∀ a ∈ X, ∀ b ∈ U, G.adj x b → G.col x b = G.col x a → b ∈ U.erase x :=
    fun _ _ _ hb h _ => mem_erase.mpr ⟨(distinct G h).symm,hb⟩
  have hc := cross G (.nil U) hno hx (by simp) (erase_subset x U) hX closed hy hz'
    (by simp) (by simp) hne.symm hY
  have := hymax z hz'
  exact ⟨x,hx,y,mem_of_mem_erase (hX.1 hy),(hX.2.1 y hy).1,by unfold inside; omega⟩

/-- Either a single very cheap row, or two disjoint edges whose four
endpoint losses, all evaluated in the original quiet graph, total at most eight. -/
theorem two_edges {k : ℕ} (hq : Quiet G U) (hsize : k + 3 ≤ U.card) :
    (∃ x ∈ U, inside G U x ≤ 2 - (k:ℤ)) ∨
    ∃ x ∈ U, ∃ y ∈ U, ∃ z ∈ U, ∃ w ∈ U,
      G.adj x y ∧ G.adj z w ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧
      inside G U x + inside G U y + inside G U z + inside G U w ≤ 8 := by
  rcases one_edge G hq (card_pos.mp (by omega)) with ⟨x,hx,h⟩|⟨x,hx,y,hy,hxy,h⟩
  · exact Or.inl ⟨x,hx,by omega⟩
  let W := (U.erase x).erase y
  have sub : W ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
  have hw : W.card + 2 = U.card := by
    have hy' : y ∈ U.erase x := mem_erase.mpr ⟨(distinct G hxy).symm,hy⟩
    rw [show W = (U.erase x).erase y from rfl,card_erase_of_mem hy',card_erase_of_mem hx]
    omega
  have cost (z : V) : inside G U z ≤ inside G W z + 2 := by
    have h1 := inside_erase G U z x
    have h2 := inside_erase G (U.erase x) z y
    unfold W
    omega
  rcases one_edge G (quiet_sub G hq sub) (card_pos.mp (by omega)) with
    ⟨z,hz,hz'⟩|⟨z,hz,w,hw',hzw,c⟩
  · have := cost z
    exact Or.inl ⟨z,sub hz,by omega⟩
  have hz' := mem_erase.mp hz
  have hw'' := mem_erase.mp hw'
  have c1 := cost z
  have c2 := cost w
  exact Or.inr ⟨x,hx,y,hy,z,sub hz,w,sub hw',hxy,hzw,
    (mem_erase.mp hz'.2).1.symm,(mem_erase.mp hw''.2).1.symm,hz'.1.symm,hw''.1.symm,by omega⟩

end Pack

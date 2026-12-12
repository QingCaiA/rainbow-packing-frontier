import Pack.Pairs

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {U : Finset V} {x y : V}

/-- The colours of these spokes disappear on deleting either endpoint. -/
private noncomputable def solo (U : Finset V) (x : V) : Finset V :=
  (U.erase x).filter fun y => G.adj x y ∧ G.col x y ∉ colors G (U.erase x) ∧
    G.col x y ∉ colors G (U.erase y)

private lemma solo_cost (hx : x ∈ U) :
    (solo G U x).card ≤ (fresh G (U.erase x) x).card := by
  have inj : Set.InjOn (G.col x) ↑(solo G U x) := by
    intro y hy z hz e
    obtain ⟨my,_,_,cy⟩ := mem_filter.mp hy
    obtain ⟨mz,adj,_⟩ := mem_filter.mp hz
    by_contra ne
    exact cy ((mem_colors G).mpr ⟨x,mem_erase.mpr ⟨(mem_erase.mp my).1.symm,hx⟩,z,
      mem_erase.mpr ⟨Ne.symm ne,mem_of_mem_erase mz⟩,adj,e.symm⟩)
  have sub : (solo G U x).image (G.col x) ⊆ fresh G (U.erase x) x := by
    intro c hc
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
    obtain ⟨my,adj,cy,_⟩ := mem_filter.mp hy
    exact (fresh_mem G).mpr ⟨y,my,adj,cy,rfl⟩
  have h := card_le_card sub
  rw [card_image_of_injOn inj] at h
  exact h

private lemma row_drop (hx : x ∈ U) (hy : y ∈ U.erase x) :
    inside G U y ≤ inside G (U.erase x) y +
      (if y ∈ solo G U x then (1:ℤ) else 0) - (if y ∈ gap G U x then (1:ℤ) else 0) := by
  have sub : (U.erase x).erase y ⊆ U.erase y := by
    intro z hz
    obtain ⟨n,h⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨n,mem_of_mem_erase h⟩
  have cf : ((fresh G (U.erase y) y).card : ℤ) ≤ (fresh G ((U.erase x).erase y) y).card +
      (if y ∈ solo G U x then (1:ℤ) else 0) := by
    by_cases hs : y ∈ solo G U x
    · have h := inside_erase G U y x
      have hgap : gap G (U.erase x) y = gap G U y := by
        ext z
        simp only [gap,mem_filter,mem_erase]
        exact ⟨fun h' => ⟨h'.1.2,h'.2⟩,fun h' => ⟨⟨fun e => h'.2.2
          (e.symm ▸ G.symm (mem_filter.mp hs).2.1),h'.1⟩,h'.2⟩⟩
      unfold inside at h
      rw [hgap] at h
      rw [if_pos hs]
      omega
    rw [if_neg hs,add_zero]
    have inc : fresh G (U.erase y) y ⊆ fresh G ((U.erase x).erase y) y := by
      intro c hc
      obtain ⟨z,hz,adj,nc,rfl⟩ := (fresh_mem G).mp hc
      have nc' : G.col y z ∉ colors G ((U.erase x).erase y) := by
        intro hm
        obtain ⟨a,ha,b,hb,ab,e⟩ := (mem_colors G).mp hm
        exact nc ((mem_colors G).mpr ⟨a,sub ha,b,sub hb,ab,e⟩)
      have take (w : V) (hw : w ∈ U.erase x) (a : G.adj y w)
          (e : G.col y w = G.col y z) : G.col y z ∈ fresh G ((U.erase x).erase y) y :=
        (fresh_mem G).mpr ⟨w,mem_erase.mpr ⟨(distinct G a).symm,hw⟩,a,
          fun h => nc' (e ▸ h),e⟩
      by_cases zx : z = x
      · subst z
        have col : G.col y x ∈ colors G (U.erase x) := by
          by_contra h
          apply hs
          refine mem_filter.mpr ⟨hy,G.symm adj,?_⟩
          rw [G.flip x y]
          exact ⟨h,nc⟩
        obtain ⟨a,ha,b,hb,ab,e⟩ := (mem_colors G).mp col
        by_cases ay : a = y
        · subst a
          exact take b hb ab e
        by_cases by' : b = y
        · subst b
          exact take a ha (G.symm ab) ((G.flip _ _).trans e)
        exact (nc' ((mem_colors G).mpr ⟨a,mem_erase.mpr ⟨ay,ha⟩,b,
          mem_erase.mpr ⟨by',hb⟩,ab,e⟩)).elim
      exact take z (mem_erase.mpr ⟨zx,mem_of_mem_erase hz⟩) adj rfl
    exact_mod_cast card_le_card inc
  have cg : ((gap G U y).card : ℤ) = (gap G (U.erase x) y).card +
      (if y ∈ gap G U x then (1:ℤ) else 0) := by
    have ge : gap G (U.erase x) y = (gap G U y).erase x := by
      ext z
      simp only [gap,mem_filter,mem_erase,and_assoc]
    rw [ge]
    obtain ⟨ny,uy⟩ := mem_erase.mp hy
    by_cases e : y ∈ gap G U x
    · have ex : x ∈ gap G U y := mem_filter.mpr ⟨hx,ny.symm,
        fun a => (mem_filter.mp e).2.2 (G.symm a)⟩
      rw [if_pos e,card_erase_of_mem ex]
      have := card_pos.mpr ⟨x,ex⟩
      omega
    have ex : x ∉ gap G U y := fun h => e (mem_filter.mpr
      ⟨uy,ny,fun a => (mem_filter.mp h).2.2 (G.symm a)⟩)
    rw [if_neg e,erase_eq_of_not_mem ex,add_zero]
  unfold inside
  omega

private lemma total_drop (hx : x ∈ U) :
    (∑ y ∈ U, inside G U y) ≤ (∑ y ∈ U.erase x, inside G (U.erase x) y) +
      2 * inside G U x := by
  have c := sum_le_sum (s := U.erase x) (fun y hy => row_drop G hx hy)
  have sg : gap G U x ⊆ U.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨(mem_filter.mp hy).2.1,(mem_filter.mp hy).1⟩
  have ss : solo G U x ⊆ U.erase x := filter_subset _ _
  rw [sum_sub_distrib,sum_add_distrib,sum_boole,sum_boole,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr ss,inter_eq_right.mpr sg] at c
  have h := solo_cost G hx
  have sum := add_sum_erase U (inside G U) hx
  unfold inside at *
  omega

private lemma bounded_inside (hq : Quiet G U) (lo : ∀ v ∈ U, 1 ≤ inside G U v)
    (hx : x ∈ U) : inside G U x ≤ 1 := by
  by_contra h
  obtain ⟨X,hX,he⟩ := star_select G (U.erase x) x
  unfold inside at h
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
  have l := lo y (mem_of_mem_erase (hX.1 hy))
  unfold inside at l
  omega

/-- The losses of all vertices of a quiet graph sum to at most its order.
The graph can be empty. -/
theorem total_inside (hq : Quiet G U) : (∑ x ∈ U, inside G U x) ≤ (U.card : ℤ) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ex : ∃ x ∈ U, inside G U x ≤ 0
    · obtain ⟨x,hx,low⟩ := ex
      have h := ih _ (erase_ssubset hx) (quiet_sub G hq (erase_subset x U))
      have c := total_drop G hx
      rw [card_erase_of_mem hx] at h
      omega
    have lo : ∀ v ∈ U, 1 ≤ inside G U v := by
      intro v hv
      have h : ¬inside G U v ≤ 0 := fun e => ex ⟨v,hv,e⟩
      omega
    have h := sum_le_sum (s := U) (fun _ hx => bounded_inside G hq lo hx)
    simpa using h

end Pack

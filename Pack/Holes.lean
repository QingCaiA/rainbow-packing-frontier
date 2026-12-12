import Pack.Basic

/-! Missing edges are counted once, even in the deletion of a triangle. -/
namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S : Finset V}

private theorem cut_count (R : V → V → Prop) [DecidableRel R] (sym : ∀ x y, R x y → R y x)
    {x : V} (hx : x ∈ S) :
    ((pairs (S.erase x)).filter (fun e => R e.1 e.2)).card +
      (S.filter fun y => y ≠ x ∧ R x y).card =
      ((pairs S).filter (fun e => R e.1 e.2)).card := by
  let A := (pairs S).filter fun e => R e.1 e.2
  let p := fun e : V × V => e.1 ≠ x ∧ e.2 ≠ x
  have remainder : (pairs (S.erase x)).filter (fun e => R e.1 e.2) = A.filter p := by
    ext ⟨a,b⟩
    simp only [A, p, pairs, mem_filter, mem_product, mem_erase]
    exact ⟨fun ⟨⟨⟨⟨ha,hsa⟩,⟨hb,hsb⟩⟩,hl⟩,hr⟩ => ⟨⟨⟨⟨hsa,hsb⟩,hl⟩,hr⟩,ha,hb⟩,
      fun ⟨⟨⟨⟨hsa,hsb⟩,hl⟩,hr⟩,ha,hb⟩ => ⟨⟨⟨⟨ha,hsa⟩,⟨hb,hsb⟩⟩,hl⟩,hr⟩⟩
  rw [remainder]
  refine Eq.trans ?_ (filter_card_add_filter_neg_card_eq_card (s := A) p)
  apply congrArg ((A.filter p).card + ·)
  apply card_bij (fun y _ => if y < x then (y,x) else (x,y))
  · intro y hy
    obtain ⟨hys,hne,hr⟩ := mem_filter.mp hy
    rcases lt_or_gt_of_ne hne with h|h
    · simp [A,p,pairs,hys,hx,h,sym x y hr]
    · simp [A,p,pairs,hys,hx,h,hr,not_lt_of_ge h.le]
  · intro a ha b hb he
    split_ifs at he with h1 h2
    · exact congrArg Prod.fst he
    · exact ((mem_filter.mp ha).2.1 (congrArg Prod.fst he)).elim
    · exact ((mem_filter.mp hb).2.1 (congrArg Prod.fst he.symm)).elim
    · exact congrArg Prod.snd he
  · rintro ⟨a,b⟩ hab
    simp only [A,p,pairs,mem_filter,mem_product] at hab
    obtain ⟨⟨⟨⟨ha,hb⟩,hl⟩,hr⟩,hne⟩ := hab
    by_cases h : a = x
    · subst a
      exact ⟨b, mem_filter.mpr ⟨hb, hl.ne', hr⟩, if_neg (not_lt_of_ge hl.le)⟩
    · have hb' : b = x := Classical.byContradiction fun h' => hne ⟨h,h'⟩
      subst b
      exact ⟨a, mem_filter.mpr ⟨ha, h, sym _ _ hr⟩, if_pos hl⟩

private theorem pairs_card (S : Finset V) : (pairs S).card = S.card.choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp [pairs]
  | @insert x S hx ih =>
    have h := cut_count (fun _ _ => True) (fun _ _ => id) (mem_insert_self x S)
    have he : ((insert x S).filter (fun y => y ≠ x ∧ True)) = S := by
      ext y
      simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨hy,hne,_⟩ => hy.resolve_left hne, fun hy =>
        ⟨Or.inr hy,fun e => hx (e ▸ hy),trivial⟩⟩
    dsimp only at h
    rw [he, erase_insert hx, filter_true_of_mem (by intros; trivial),
      filter_true_of_mem (by intros; trivial)] at h
    rw [card_insert_of_not_mem hx, Nat.choose_succ_succ, Nat.choose_one_right,
      ← h, ih, add_comm]

theorem total_pairs (S : Finset V) :
    (edges G S).card + (holes G S).card = S.card.choose 2 := by
  exact (filter_card_add_filter_neg_card_eq_card (s := pairs S)
    (fun e => G.adj e.1 e.2)).trans (pairs_card S)

theorem no_holes (h : Complete G S) : (holes G S).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_not_mem
  rintro ⟨x,y⟩ he
  simp only [holes, pairs, mem_filter, mem_product] at he
  exact he.2 (h x he.1.1.1 y he.1.1.2 he.1.2.ne)

theorem holes_erase {x : V} (hx : x ∈ S) :
    (holes G (S.erase x)).card + (gap G S x).card = (holes G S).card :=
  cut_count (fun a b => ¬G.adj a b) (fun _ _ h ha => h (G.symm ha)) hx

private theorem gap_same {x y : V} (h : G.adj x y) :
    gap G (S.erase y) x = gap G S x := by
  ext z
  simp only [gap, mem_filter, mem_erase]
  exact ⟨fun ⟨⟨_,hz⟩,ht⟩ => ⟨hz,ht⟩, fun ⟨hz,hn,ha⟩ =>
    ⟨⟨fun e => ha (e.symm ▸ h),hz⟩,hn,ha⟩⟩

theorem holes_triple {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (ht : Tri G x y z) :
    (holes G (S \ {x,y,z})).card + (gap G S x).card + (gap G S y).card +
      (gap G S z).card = (holes G S).card := by
  obtain ⟨hxy,hxz,hyz,_⟩ := ht
  have hy' : y ∈ S.erase z := mem_erase.mpr ⟨distinct G hyz,hy⟩
  have hx' : x ∈ (S.erase z).erase y :=
    mem_erase.mpr ⟨distinct G hxy,mem_erase.mpr ⟨distinct G hxz,hx⟩⟩
  have h1 := holes_erase G hx'
  have h2 := holes_erase G hy'
  rw [gap_same G hxy,gap_same G hxz] at h1
  rw [gap_same G hyz] at h2
  rw [sdiff_insert,sdiff_insert,sdiff_singleton_eq_erase,h1,h2,holes_erase G hz]

end Pack

import Pack.SingleBlock
import Pack.Tent

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S H : Finset V} {k : ℕ} {t : ℤ}

/-- Three rows suffice below the transition. -/
theorem triple_minimum (hg : Complete G S) (hp : Packing G S k H)
    (hn : ¬Has G S (k+1)) (hs : 3*k+3 ≤ S.card)
    (hl : ∀ x ∈ S, t ≤ inside G S x) : 3*t ≤ 7*(k:ℤ)+3 := by
  let U := S \ H
  have sub : U ⊆ S := sdiff_subset
  have hH := pack_size G hp
  have hU : 3 ≤ U.card := by
    have := le_card_sdiff H S
    unfold U
    omega
  obtain ⟨A,loss,row,pair⟩ := links G (show U = S \ H from rfl)
  have many (x : V) (hx : x ∈ U) : t ≤ (A x ∩ H).card + (1:ℤ) := by
    obtain ⟨X,hX,e⟩ := star_select G (U.erase x) x
    have hi := independent_star G (rest_quiet G hp hn) hx hX
    have sz := complete_width G hg X (hX.1.trans ((erase_subset x U).trans sub)) hi
    have hh := (hl x (sub hx)).trans (loss x hx)
    unfold inside at hh
    omega
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < U.card by omega)
  have hxy : y ∈ U.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((U.erase x).erase y).card by
    rw [card_erase_of_mem hxy,card_erase_of_mem hx]
    omega)
  simp only [mem_erase] at hz
  obtain ⟨zy,zx,hz⟩ := hz
  let B := (A x ∩ H) ∩ (A y ∩ H)
  have m : B ⊆ H := inter_subset_left.trans inter_subset_right
  have pr (b : V) (hb : b ∈ B) : Tri G x y b := by
    exact pair x hx y hy (hg _ (sub hx) _ (sub hy) xy) b
      (mem_inter.mp (mem_inter.mp hb).1).1 (mem_inter.mp (mem_inter.mp hb).2).1
  have b := exchange G hp hn (sub hx) (sub hz) (sub hy) (mem_sdiff.mp hx).2
    (mem_sdiff.mp hz).2 (mem_sdiff.mp hy).2 zx.symm xy zy (row z hz) pr
  rw [inter_eq_left.mpr m] at b
  have c := card_union_add_card_inter (A x ∩ H) (A y ∩ H)
  have d := card_le_card (union_subset (inter_subset_right : A x ∩ H ⊆ H)
    (inter_subset_right : A y ∩ H ⊆ H))
  have := many x hx
  have := many y hy
  have := many z hz
  unfold B at b
  omega

private theorem last_six (hg : Complete G S) (hp : Packing G S 2 H)
    (hn : ¬Has G S (2+1)) (hs : S.card = 12)
    (hl : ∀ x ∈ S, t ≤ inside G S x) : t ≤ 4 := by
  let U := S \ H
  have sub : U ⊆ S := sdiff_subset
  have dis : Disjoint U H := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have eq : U.card = 6 := by
    have e : U.card + H.card = S.card := card_sdiff_add_card_eq_card (pack_sub G hp)
    rw [pack_size G hp] at e
    omega
  obtain ⟨A,loss,_,pair⟩ := links G (show U = S \ H from rfl)
  have h1 := columns_max G hp hn sub dis (width_sub G (complete_width G hg) sub) A pair
  have h2 := total_inside G (U := U) (rest_quiet G hp hn)
  have h3 := sum_le_sum (s := U) (fun x hx => (hl x (sub hx)).trans (loss x hx))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← Nat.cast_sum] at h3
  rw [eq] at h1 h2 h3
  omega

/-- Full minimum-loss estimate in a complete host, with the one exceptional
six-vertex base treated separately. -/
theorem dense_minimum (hg : Complete G S) (hp : Packing G S k H)
    (hn : ¬Has G S (k+1)) (hk : 1 ≤ k) (hs : 3*k+3 ≤ S.card) (ex : 7 ≤ S.card)
    (hl : ∀ x ∈ S, t ≤ inside G S x) :
    t ≤ (k:ℤ)+1 + (if S.card+1 < turn k then 2*((k:ℤ)-1)
      else if S.card < turn k then (k:ℤ)-1 else 0) := by
  by_cases h : k = 1
  · subst k
    have := single_block G hg hp hn ex hl
    split_ifs <;> omega
  unfold turn
  split
  · have := triple_minimum G hg hp hn hs hl
    omega
  by_cases j : k = 2 ∧ S.card = 12
  · obtain ⟨rfl,hj⟩ := j
    have := last_six G hg hp hn hj hl
    split <;> omega
  have := column_bound G hp hn (width_sub G (complete_width G hg) sdiff_subset)
    (by decide) (by omega) (by omega) hl
  split <;> omega

theorem dense_triangle (hg : Complete G S) (hn : ¬Has G S (k+1)) (hk : 1 ≤ k)
    (hs : 3*k+3 ≤ S.card) (ex : 7 ≤ S.card)
    (packs : ∀ v ∈ S, Has G (S.erase v) k) (hl : ∀ v ∈ S, 2 ≤ inside G S v) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Tri G a b c ∧
      score G S - score G (S \ {a,b,c}) ≤ 7*(k:ℤ)+2 +
        (if S.card+1 < turn k then 2*((k:ℤ)-1)
          else if S.card < turn k then (k:ℤ)-1 else 0) := by
  have hne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨a,ha,hm⟩ := exists_min_image S (inside G S) hne
  obtain ⟨H,hp⟩ := packs a ha
  have h1 := dense_minimum G hg (enlarge G hp (erase_subset _ _)) hn hk hs ex hm
  obtain ⟨b,hb,c,hc,ht,h⟩ := pivot_cost G hn (complete_width G hg) ha hm (hl a ha) packs
  refine ⟨a,ha,b,hb,c,hc,ht,?_⟩
  rw [if_pos (show ((1:ℕ):ℤ) < inside G S a by have := hl a ha; omega)] at h
  unfold rowLimit at h
  omega

/-- Up to 3k+2 vertices the trivial complete-host bound fits below the
extension of the line of slope one. -/
theorem tiny_bound (hk : 1 ≤ k) (hs : S.card ≤ 3*k+2) :
    2*score G S ≤ tent k S.card := by
  have h1 := total_pairs G S
  have h2 : (colors G S).card ≤ (edges G S).card := card_image_le
  have h3 : 2*(S.card.choose 2 : ℤ) = (S.card:ℤ)*(S.card-1) := by
    cases S.card with
    | zero => decide
    | succ n =>
      rw [choose_double,Nat.cast_succ]
      ring
  have h4 : 2*score G S ≤ (S.card:ℤ)*(S.card-1) := by unfold score; omega
  have p : 0 ≤ 3*(k:ℤ)+2-S.card := by omega
  have q : 0 ≤ 3*(k:ℤ)-1+S.card := by omega
  unfold tent turn
  rw [max_eq_right (by omega)]
  push_cast
  linarith only [h4,mul_nonneg p q]

end Pack

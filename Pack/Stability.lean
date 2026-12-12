import Pack.Packing

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S W H : Finset V} {v x y : V} {k : ℕ}

/-- Twice the score shortfall from the linear formula. -/
noncomputable def deficit (S : Finset V) (m : ℕ) : ℤ :=
  2*(m : ℤ)*S.card - (m : ℤ)*(m+1) - 2*score G S

theorem deficit_erase (hv : v ∈ S) :
    deficit G (S.erase v) k + 2*(gap G S v).card ≤ deficit G S (k+1) := by
  obtain ⟨X,hX,he⟩ := star_select G (S.erase v) v
  have hXc := card_le_card hX.1
  have hp : 1 ≤ S.card := card_pos.mpr ⟨v,hv⟩
  have h1 := score_erase G hv
  rw [card_erase_of_mem hv] at hXc
  have h2 : score G S ≤ score G (S.erase v) + S.card - 1 - (gap G S v).card := by omega
  unfold deficit
  rw [card_erase_of_mem hv,Nat.cast_sub hp,Nat.cast_add,Nat.cast_one]
  linarith only [h2]

/-- Large packings have a cheap triangle unless there is an essential
vertex. For small residual targets use the older three-row estimate. -/
theorem essential {r d : ℕ} (hk : 1 ≤ k) (rp : 1 ≤ d) (hr : Width G S d)
    (hn : ¬ Has G S (k+1))
    (h : min (6*(k+1)) (5*(k+1)+d) + r ≤ S.card)
    (hg : k+1+10*r+7 ≤ S.card)
    (hdef : deficit G S (k+1) ≤ 2*r) :
    ∃ v ∈ S, ¬ Has G (S.erase v) k := by
  by_contra hpacks
  have packs : ∀ v ∈ S, Has G (S.erase v) k := by
    intro v hv
    by_contra hn'
    exact hpacks ⟨v,hv,hn'⟩
  have hp : S.Nonempty := card_pos.mp (by omega)
  let t : ℤ := 2*((k : ℤ)+1)-2*r
  have hl : ∀ x ∈ S, t ≤ 2*(score G S - score G (S.erase x)) := by
    intro x hx
    have hn' : ¬Has G (S.erase x) (k+1) := by
      rintro ⟨H,hp'⟩
      exact hn ⟨H,enlarge G hp' (erase_subset _ _)⟩
    have h1 := edit_bound G (m := k+1) (by omega) (by omega : 1 ≤ d) (width_sub G hr (erase_subset x S)) hn' (by rw [card_erase_of_mem hx]; omega)
    rw [card_erase_of_mem hx,Nat.cast_sub (show 1 ≤ S.card by omega),Nat.cast_one] at h1
    unfold t
    unfold deficit at hdef
    push_cast at h1 hdef
    linarith only [hdef,h1]

  have need (a b c : V) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ht : Tri G a b c) :
      (S.card : ℤ) + 2*k-1-r ≤ score G S - score G (S \ {a,b,c}) := by
    obtain ⟨_,he,hw⟩ := remove_three G ha hb hc ht hn
    have hW := edit_bound G hk rp (width_sub G hr sdiff_subset) hw (by omega)
    have he' : ((S \ {a,b,c}).card : ℤ) = S.card - (3 : ℤ) := by omega
    rw [he'] at hW
    unfold deficit at hdef
    push_cast at hdef
    linarith only [hW,hdef]
  by_cases p : r < k
  · have hl' : ∀ x ∈ S, 2 ≤ inside G S x := by
      intro x hx
      have h1 := hl x hx
      rw [lost_eq G hx] at h1
      unfold t at h1
      omega
    obtain ⟨a,ha,b,hb,c,hc,ht,cost⟩ := cheap_triangle G hk rp hr hn packs hp hl'
    have := need a b c ha hb hc ht
    unfold cut at cost
    split at cost <;> omega
  have hex : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, Tri G a b c := by
    by_contra hno
    have hh := single G hp hno
    have h₁ : 1 ≤ (k : ℤ) := by omega
    have h₂ : 2*(r:ℤ)+1 ≤ 2*(S.card : ℤ)-k-3 := by omega
    unfold deficit at hdef
    push_cast at hdef
    linarith only [hdef,hh,h₂,mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ 2*(S.card : ℤ)-k-3 by omega)]
  obtain ⟨a,ha,b,hb,c,hc,ht⟩ := hex
  have := need a b c ha hb hc ht
  have h3 := three_rows G hn ha hb hc ht packs (show t ≤ 2*(k : ℤ)+4 by unfold t; omega) hl
  unfold t at h3
  omega

/-- A small deficit forces a cover by m-1 vertices. The shortfall on the
remaining set pays also for all missing edges incident with the cover. -/
theorem core {d r m : ℕ} (hm : 1 ≤ m) (rp : 1 ≤ d) (hr : Width G S d) (hn : ¬ Has G S m)
    (h : min (6*m) (5*m+d) + r ≤ S.card) (hg : m+10*r+7 ≤ S.card)
    (hdef : deficit G S m ≤ 2*r) :
    ∃ W ⊆ S, W.card + m = S.card + 1 ∧ ¬ Has G W 1 ∧
      deficit G W 1 + 2*((holes G S).card - ((holes G W).card : ℤ)) ≤ deficit G S m := by
  induction m generalizing S with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      exact ⟨S,Subset.refl _,rfl,hn,by simp⟩
    obtain ⟨v,hv,hn'⟩ := essential G (by omega) rp hr hn h hg hdef
    have he := card_erase_of_mem hv
    have hd := deficit_erase G (k := k) hv
    obtain ⟨W,hw,hc,ha,hb⟩ := ih (S := S.erase v) (by omega) (width_sub G hr (erase_subset v S)) hn' (by omega)
      (by omega) (by omega)
    have hq := holes_erase G hv
    exact ⟨W,hw.trans (erase_subset _ _),by omega,ha,by omega⟩

end Pack

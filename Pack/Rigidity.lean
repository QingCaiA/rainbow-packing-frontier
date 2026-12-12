import Pack.Exact
import Pack.Near

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S : Finset V} {m k : ℕ}

theorem complete_edit (hm : 1 ≤ m) (hg : Complete G S) (h : 5*m ≤ S.card + 2)
    (hn : ¬Has G S m) :
    2*score G S ≤ 2*(m:ℤ)*S.card - (m:ℤ)*(m+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hh := complete_bound G hg (card_pos.mp (by omega)) hn
  rw [tent_large k S.card (by unfold turn; omega)] at hh
  rw [Nat.cast_succ]
  convert hh using 2

theorem complete_threshold (hm : 1 ≤ m) (hg : Complete G S) (h : 5*m ≤ S.card+2)
    (he : m*S.card < (colors G S).card + (m+1).choose 2) : Has G S m := by
  by_contra hn
  have h1 := complete_edit G hm hg h hn
  have h2 := no_holes G hg
  have h3 := choose_double m
  have h4 : ((m*S.card : ℕ) : ℤ) = (m : ℤ)*S.card := by simp
  rw [mul_assoc 2 (m : ℤ), ← h4] at h1
  unfold score at h1
  omega

private lemma critical_vertex (hk : 1 ≤ k) (hg : Complete G S) (hn : ¬Has G S (k+1))
    (h : 5*(k+1) ≤ S.card+1) (hd : deficit G S (k+1) ≤ 0) :
    ∃ v ∈ S, ¬Has G (S.erase v) k := by
  by_contra bad
  have packs : ∀ v ∈ S, Has G (S.erase v) k :=
    fun v hv => Classical.byContradiction fun e => bad ⟨v,hv,e⟩
  have subg (W : Finset V) (hw : W ⊆ S) : Complete G W :=
    fun x hx y hy => hg x (hw hx) y (hw hy)
  unfold deficit at hd
  push_cast at hd
  have hl : ∀ x ∈ S, 2 ≤ inside G S x := by
    intro x hx
    have hn' : ¬Has G (S.erase x) (k+1) := by
      rintro ⟨H,hp⟩
      exact hn ⟨H,enlarge G hp (erase_subset _ _)⟩
    have h1 := complete_edit G (by omega) (subg _ (erase_subset x S))
      (by rw [card_erase_of_mem hx]; omega) hn'
    rw [card_erase_of_mem hx,Nat.cast_sub (show 1 ≤ S.card by omega)] at h1
    push_cast at h1
    rw [← lost_eq G hx]
    linarith only [h1,hd,show 1 ≤ (k:ℤ) by omega]
  obtain ⟨a,ha,b,hb,c,hc,ht,cost⟩ := dense_triangle G hg hn hk (by omega) (by omega) packs hl
  obtain ⟨sub,eq,free⟩ := remove_three G ha hb hc ht hn
  have h1 := complete_edit G hk (subg _ sub.1) (by omega) free
  rw [show ((S \ {a,b,c}).card:ℤ) = S.card - (3:ℤ) by omega] at h1
  rw [if_neg (by unfold turn; omega),if_neg (by unfold turn; omega)] at cost
  linarith only [h1,hd,cost,show 5*((k:ℤ)+1) ≤ S.card+1 by omega]

/-- Above the crossover every equality colouring admits a cover of
size m-1 leaving a quiet graph with the extremal number of colours. -/
theorem complete_equality (hm : 1 ≤ m) (hg : Complete G S) (hn : ¬Has G S m)
    (h : 5*m ≤ S.card+1) (hd : deficit G S m ≤ 0) :
    ∃ W ⊆ S, W.card + m = S.card+1 ∧ Quiet G W ∧ (colors G W).card + 1 = W.card := by
  induction m generalizing S with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      have hq := quiet_of_no_one G hn
      have hs := single G (card_pos.mp (by omega)) hq
      have := no_holes G hg
      simp only [deficit,Nat.cast_one,score] at hd
      unfold score at hs
      exact ⟨S,Subset.refl _,rfl,hq,by omega⟩
    obtain ⟨v,hv,b⟩ := critical_vertex G (by omega) hg hn h hd
    have e := card_erase_of_mem hv
    have h1 := deficit_erase G (k := k) hv
    have cg : Complete G (S.erase v) :=
      fun x hx y hy => hg x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
    obtain ⟨W,hw,eq,hq,co⟩ := ih (by omega) cg b (by omega) (by omega)
    exact ⟨W,hw.trans (erase_subset _ _),by omega,hq,co⟩

end Pack

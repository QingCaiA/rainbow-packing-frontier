import Pack.Stability
import Pack.Defect

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S W H : Finset V} {v x y : V} {k : ℕ}

theorem holes_mono (hw : W ⊆ S) : (holes G W).card ≤ (holes G S).card := by
  apply card_le_card
  rintro ⟨a,b⟩ he
  simp only [holes,pairs,mem_filter,mem_product] at he ⊢
  exact ⟨⟨⟨hw he.1.1.1,hw he.1.1.2⟩,he.1.2⟩,he.2⟩

/-- A near-extremal host has few missing edges, independently of the
number of vertices. The single-triangle statement needs no size condition. -/
theorem near {d r m : ℕ} (hm : 1 ≤ m) (rp : 1 ≤ d) (hr : Width G S d) (hn : ¬Has G S m)
    (hrange : m = 1 ∨ (min (6*m) (5*m+d) + r ≤ S.card ∧ m+10*r+7 ≤ S.card))
    (hd : deficit G S m ≤ 2*r) :
    (holes G S).card ≤ r*(r+1) := by
  rcases hrange with rfl|⟨h,hg⟩
  · apply single_holes G (quiet_of_no_one G hn)
    simp only [deficit,Nat.cast_one] at hd
    omega
  obtain ⟨W,hw,he,hnw,hwdef⟩ := core G hm rp hr hn h hg hd
  have hpos : W.Nonempty := card_pos.mp (by omega)
  have hq := holes_mono G hw
  have hw' := quiet_of_no_one G hnw
  have hs := single G hpos hw'
  let j := (holes G S).card - (holes G W).card
  have hj : (holes G S).card = (holes G W).card + j := by unfold j; omega
  have h1 : j ≤ r := by simp only [deficit,Nat.cast_one] at hwdef hd; omega
  have h2 : (W.card : ℤ) - 1 - score G W ≤ ((r-j : ℕ) : ℤ) := by
    simp only [deficit,Nat.cast_one] at hwdef hd
    omega
  have h3 := single_holes G hw' h2
  have h4 : (r-j)*(r-j+1)+j ≤ r*(r+1) := by
    have h5 := Nat.mul_le_mul (show r-j ≤ r by omega) (show r-j ≤ r by omega)
    rw [Nat.mul_add,Nat.mul_add r,Nat.mul_one,Nat.mul_one]
    omega
  omega

theorem equality {d m : ℕ} (hm : 1 ≤ m) (rp : 1 ≤ d) (hr : Width G S d) (hn : ¬Has G S m)
    (h : min (6*m) (5*m+d) ≤ S.card) (hg : m+7 ≤ S.card) (hd : deficit G S m = 0) :
    (holes G S).card = 0 ∧ ∃ W ⊆ S, W.card + m = S.card + 1 ∧ Quiet G W ∧
      (colors G W).card + 1 = W.card ∧
      (colors G S).card + (edges G W).card = (colors G W).card + (edges G S).card := by
  have hq : (holes G S).card = 0 := by
    have := near G (r := 0) hm rp hr hn (.inr ⟨h,by omega⟩) (by omega)
    omega
  obtain ⟨W,hw,he,hnw,hwdef⟩ := core G (r := 0) hm rp hr hn h (by omega) (by omega)
  have hw' := quiet_of_no_one G hnw
  have hs := single G (card_pos.mp (show 0 < W.card by omega)) hw'
  have hq' := holes_mono G hw
  have hc : (colors G W).card + 1 = W.card := by
    simp only [deficit,Nat.cast_one,score] at hwdef hd hs
    omega
  refine ⟨hq,W,hw,he,hw',hc,?_⟩
  have h1 := total_pairs G S
  have h2 := total_pairs G W
  have h3 : (W.card : ℤ) = S.card - (m : ℤ) + 1 := by omega
  have hi (n : ℕ) (hn' : 1 ≤ n) : 2 * (n.choose 2 : ℤ) = ((n:ℤ)-1)*n := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [choose_double, Nat.cast_succ]
    ring
  have j1 := hi S.card (by omega)
  have j2 := hi W.card (by omega)
  rw [h3] at j2
  have j3 : (S.card.choose 2 : ℤ) - W.card.choose 2 =
      (colors G S).card - ((colors G W).card : ℤ) := by
    unfold deficit score at hd
    have j4 : ((colors G W).card : ℤ) = S.card - (m : ℤ) := by omega
    have j5 : ((holes G S).card : ℤ) = 0 := by omega
    linarith only [j1,j2,j4,j5,hd]
  omega

end Pack

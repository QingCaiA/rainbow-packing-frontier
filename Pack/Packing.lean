import Pack.Main
import Pack.Sharp

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S : Finset V} {m r : ℕ}

theorem edit_bound (hm : 1 ≤ m) (rp : 1 ≤ r) (hr : Width G S r)
    (hn : ¬Has G S m) (h : min (6*m) (5*m+r) ≤ S.card+1) :
    2*score G S ≤ 2*(m:ℤ)*S.card - (m:ℤ)*(m+1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have ne : S.Nonempty := card_pos.mp (by omega)
  have hh := envelope G rp hr ne hn
  rw [cap_large r k S.card (by unfold cut; omega)] at hh
  rw [Nat.cast_succ]
  convert hh using 2

/-- The packing theorem for an arbitrary upper bound on independence. -/
theorem packing (hm : 1 ≤ m) (rp : 1 ≤ r) (hr : Width G S r)
    (h : min (6*m) (5*m+r) ≤ S.card+1)
    (he : S.card.choose 2 + m*S.card <
      (edges G S).card + (colors G S).card + (m+1).choose 2) :
    Has G S m := by
  by_contra hn
  have h1 := edit_bound G hm rp hr hn h
  have h2 := total_pairs G S
  have h3 := choose_double m
  have h4 : ((m*S.card : ℕ) : ℤ) = (m : ℤ)*S.card := by simp
  rw [mul_assoc 2 (m : ℤ), ← h4] at h1
  unfold score at h1
  omega

theorem unrestricted (hm : 1 ≤ m) (h : 6*m ≤ S.card+1)
    (he : S.card.choose 2 + m*S.card <
      (edges G S).card + (colors G S).card + (m+1).choose 2) :
    Has G S m :=
  packing G hm (r := S.card) (by omega) (fun _ sub _ => card_le_card sub) (by omega) he

/-- Conjecture 1.4 throughout its order range for hosts of independence at most 3. -/
theorem critical (hm : 1 ≤ m) (hr : Width G S 3) (h : 5*m+2 ≤ S.card)
    (he : S.card.choose 2 + m*S.card <
      (edges G S).card + (colors G S).card + (m+1).choose 2) :
    Has G S m :=
  packing G hm (by decide) hr (by omega) he

omit [LinearOrder V] in
theorem complete_width (hg : Complete G S) : Width G S 1 := by
  intro I sub ind
  apply card_le_one.mpr
  intro x hx y hy
  by_contra ne
  exact ind x hx y hy (hg _ (sub hx) _ (sub hy) ne)

/-- A colour-only formulation for complete hosts. -/
theorem complete_packing (hm : 1 ≤ m) (hg : Complete G S) (h : 5*m ≤ S.card)
    (he : m*S.card < (colors G S).card + (m+1).choose 2) : Has G S m := by
  have := no_holes G hg
  have := total_pairs G S
  exact packing G hm (by decide) (complete_width G hg) (by omega) (by omega)

end Pack

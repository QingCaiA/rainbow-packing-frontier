import Pack.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Interval.Finset.Nat

/-!
Construction 2.1 of arXiv:2402.18053. The exceptional vertices are the
first p vertices. Reverse the order on the remaining vertices so that
their internal edge colours depend only on the larger endpoint.
-/

namespace Pack
open Finset
noncomputable section

noncomputable def sharpGraph (p : ℕ) : Graph ℕ where
  adj x y := x ≠ y
  symm h := Ne.symm h
  loop _ := not_not.mpr rfl
  col x y := Nat.pair (min (min x y) p) (max x y)
  flip x y := by rw [min_comm x y, max_comm x y]

private noncomputable def row (n i : ℕ) : Finset ℕ :=
  (Ico (i+1) n).image (Nat.pair i)

private lemma rows (p n : ℕ) :
    colors (sharpGraph p) (range n) = (range (p+1)).biUnion (row n) := by
  ext c
  rw [mem_colors, mem_biUnion]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    change x ≠ y at hxy
    rw [mem_range] at hx hy
    exact ⟨min (min x y) p, mem_range.mpr (by omega),
      mem_image.mpr ⟨max x y, mem_Ico.mpr (by omega), rfl⟩⟩
  · rintro ⟨i, hi, hc⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hc
    rw [mem_Ico] at hj
    rw [mem_range] at hi
    refine ⟨i, mem_range.mpr (by omega), j, mem_range.mpr hj.2, (show i ≠ j by omega), ?_⟩
    simp only [sharpGraph, Nat.pair_eq_pair]
    omega

private lemma rowSum (n m : ℕ) (hmn : m ≤ n) :
    (∑ i ∈ range m, (row n i).card) * 2 + m*(m+1) = 2*m*n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hc : (row n m).card = n - (m+1) := by
      rw [row, card_image_of_injective _ (fun _ _ h => (Nat.pair_eq_pair.mp h).2),
        Nat.card_Ico]
    rw [sum_range_succ, hc]
    nlinarith [ih (by omega), Nat.sub_add_cancel hmn]

private lemma colorCount (p n : ℕ) (hn : p+1 ≤ n) :
    (colors (sharpGraph p) (range n)).card * 2 + (p+1)*(p+1+1) = 2*(p+1)*n := by
  have hd : (↑(range (p+1)) : Set ℕ).PairwiseDisjoint (row n) := by
    intro i _ j _ hne
    rw [Function.onFun, disjoint_left]
    intro c hi hj
    obtain ⟨a, _, ha⟩ := mem_image.mp hi
    obtain ⟨b, _, hb⟩ := mem_image.mp hj
    exact hne (Nat.pair_eq_pair.mp (ha.trans hb.symm)).1
  rw [rows, card_biUnion hd]
  exact rowSum n (p+1) hn

private lemma hitsFirst {p x y z : ℕ} (h : Tri (sharpGraph p) x y z) :
    x < p ∨ y < p ∨ z < p := by
  obtain ⟨_, _, _, h₁, h₂, h₃⟩ := h
  simp only [sharpGraph, Ne, Nat.pair_eq_pair] at h₁ h₂ h₃
  omega

private lemma covered {p k : ℕ} {S H : Finset ℕ} (h : Packing (sharpGraph p) S k H) :
    k ≤ (H ∩ range p).card := by
  induction h with
  | nil => exact Nat.zero_le _
  | @add k H x y z _ _ _ _ hx hy hz ht ih =>
    have hs : H ∩ range p ⊆ insert x (insert y (insert z H)) ∩ range p := by
      intro w hw
      exact mem_inter.mpr ⟨by simp [(mem_inter.mp hw).1], (mem_inter.mp hw).2⟩
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt ih
    apply card_lt_card
    apply (ssubset_iff_of_subset hs).mpr
    rcases hitsFirst ht with h | h | h
    · exact ⟨x, mem_inter.mpr ⟨by simp, mem_range.mpr h⟩, fun f => hx (mem_inter.mp f).1⟩
    · exact ⟨y, mem_inter.mpr ⟨by simp, mem_range.mpr h⟩, fun f => hy (mem_inter.mp f).1⟩
    · exact ⟨z, mem_inter.mpr ⟨by simp, mem_range.mpr h⟩, fun f => hz (mem_inter.mp f).1⟩

/-- The complete graph attaining the proposed boundary without the required packing. -/
theorem sharp {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∃ G : Graph ℕ, Complete G (range n) ∧
      (colors G (range n)).card * 2 + m*(m+1) = 2*m*n ∧ ¬ Has G (range n) m := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  refine ⟨sharpGraph p, fun _ _ _ _ h => h, colorCount p n hmn, ?_⟩
  rintro ⟨H, hH⟩
  have h := (covered hH).trans (card_le_card (inter_subset_right : H ∩ range p ⊆ range p))
  rw [card_range] at h
  omega

end
end Pack

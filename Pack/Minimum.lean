import Pack.Links
import Pack.Total
import Pack.Columns

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S H : Finset V} {k r : ℕ} {t : ℤ}

/-- Bound the minimum using only the independence number off the packing. -/
theorem column_bound (hp : Packing G S k H) (hn : ¬ Has G S (k+1))
    (hr : Width G (S \ H) r) (rp : 1 ≤ r)
    (hsize : 3*k+r+6 ≤ S.card) (hlarge : 5*k < S.card)
    (hl : ∀ a ∈ S, t ≤ inside G S a) : t ≤ k+(r:ℤ) := by
  let U := S \ H
  have sub : U ⊆ S := sdiff_subset
  have dis : Disjoint U H := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have eq : U.card + 3*k = S.card := by
    rw [← pack_size G hp]
    exact card_sdiff_add_card_eq_card (pack_sub G hp)
  obtain ⟨A,loss,_,pair⟩ := links G (show U = S \ H from rfl)
  have h1 := columns_strong G (U := U) hp hn sub dis hr (by omega) A pair
  have h2 := total_inside G (U := U) (rest_quiet G hp hn)
  have h3 := sum_le_sum (s := U) (fun x hx => (hl x (sub hx)).trans (loss x hx))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← Nat.cast_sum] at h3
  have h4 : ((∑ x ∈ U, (A x ∩ H).card : ℕ) : ℤ) ≤ (k:ℤ)*(U.card + 2*(r:ℤ)) := by
    exact_mod_cast h1
  by_contra h
  have h5 : (k:ℤ) + (r:ℤ) + 1 ≤ t := by omega
  have h6 : 2*(k:ℤ) < U.card := by omega
  have h7 := mul_lt_mul_of_pos_right h6 (show (0:ℤ) < r by omega)
  have h8 := mul_le_mul_of_nonneg_left h5 (Int.natCast_nonneg U.card)
  linarith only [h2,h3,h4,h7,h8]

theorem threshold_minimum (hp : Packing G S k H) (hn : ¬ Has G S (k+1))
    (hr : Width G S r) (rp : 1 ≤ r) (hk : 1 ≤ k)
    (hsize : min (6*k+5) (5*k+r+4) ≤ S.card + 1)
    (hl : ∀ a ∈ S, t ≤ inside G S a) :
    t ≤ 2*k+2 ∧ (2 ≤ k → r ≤ k+1 → t ≤ k+(r:ℤ)) := by
  refine ⟨two_pair_bound G hp hn (by omega) hl,?_⟩
  intro big small
  exact column_bound G hp hn (width_sub G hr sdiff_subset) rp (by omega) (by omega) hl

end Pack

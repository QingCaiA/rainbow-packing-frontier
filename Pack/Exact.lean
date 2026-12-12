import Pack.Dense
import Pack.Six
import Pack.Clique

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V) {S : Finset V} {k m : ℕ}

theorem complete_bound (hg : Complete G S) (ne : S.Nonempty)
    (hn : ¬ Has G S (k+1)) : 2*score G S ≤ tent k S.card := by
  induction S using Finset.strongInductionOn generalizing k with
  | _ S ih =>
    by_cases hk : k = 0
    · subst k
      rw [tent_zero]
      have := single G ne (quiet_of_no_one G hn)
      omega
    have hk' : 1 ≤ k := by omega
    have pos := card_pos.mpr ne
    by_cases tiny : S.card ≤ 3*k+2
    · exact tiny_bound G hk' tiny
    by_cases sm : S.card = 6
    · have h : k = 1 := by omega
      subst k
      have b := six G hg sm hn
      have e : tent 1 S.card = 22 := by rw [sm]; decide
      rw [e]
      unfold score
      omega
    have subg (W : Finset V) (h : W ⊆ S) : Complete G W := fun x hx y hy => hg x (h hx) y (h hy)
    have small (W : Finset V) (hw : W ⊂ S) (nW : 1 ≤ W.card) (hw' : ¬Has G W k) :
        2*score G W ≤ tent (k-1) W.card := by
      exact ih W hw (subg _ hw.1) (card_pos.mp nW) (by rw [Nat.sub_add_cancel hk']; exact hw')
    by_cases hl : ∃ v ∈ S, inside G S v ≤ 1
    · obtain ⟨v,hv,h⟩ := hl
      have h1 : 2*score G (S.erase v) ≤ tent k (S.erase v).card := by
        rcases (S.erase v).eq_empty_or_nonempty with e|e
        · rw [e]
          simpa [score,colors,holes,edges,pairs] using tent_empty k hk'
        apply ih _ (erase_ssubset hv) (subg _ (erase_subset _ _)) e
        rintro ⟨H,hp⟩
        exact hn ⟨_,enlarge G hp (erase_subset _ _)⟩
      rw [card_erase_of_mem hv] at h1
      have := tent_light k S.card pos
      have := lost_le G hv
      omega
    by_cases he : ∃ v ∈ S, ¬Has G (S.erase v) k
    · obtain ⟨v,hv,h⟩ := he
      have h1 := small _ (erase_ssubset hv) (by rw [card_erase_of_mem hv]; omega) h
      rw [card_erase_of_mem hv] at h1
      have := tent_drop k S.card hk' pos
      have := erase_cost G hv
      omega
    have packs : ∀ v ∈ S, Has G (S.erase v) k :=
      fun v hv => Classical.byContradiction fun bad => he ⟨v,hv,bad⟩
    have heavy : ∀ x ∈ S, 2 ≤ inside G S x := by
      intro x hx
      have h : ¬ inside G S x ≤ 1 := fun e => hl ⟨x,hx,e⟩
      omega
    obtain ⟨a,ha,b,hb,c,hc,ht,hcost⟩ := dense_triangle G hg hn hk' (by omega) (by omega) packs heavy
    obtain ⟨sub,eq,bad⟩ := remove_three G ha hb hc ht hn
    have h1 := small _ sub (by omega) bad
    rw [show (S \ {a,b,c}).card = S.card-3 by omega] at h1
    have h2 := tent_triple k S.card hk' (by omega)
    have lo : 5*(k:ℤ)+3 ≤ (max S.card (turn k) : ℕ) := by unfold turn; omega
    omega

/-- Exact maximum number of colours in a complete host avoiding
m vertex-disjoint, individually rainbow triangles. -/
noncomputable def optimum (m n : ℕ) : ℤ :=
  if n+1 < 3*m then (n.choose 2 : ℤ)
  else max ((m:ℤ)*n - ((m+1).choose 2 : ℕ))
    ((((3*m-1).choose 2 : ℕ) : ℤ) + n - (3*(m:ℤ)-1))

theorem two_lines {n : ℕ} (hs : 3*(k+1) ≤ n+1) :
    tent k n = 2*optimum (k+1) n := by

  have h₁ := choose_double (k+1)
  have h₂ := choose_double (3*(k+1)-2)
  rw [show 3*(k+1)-2+1 = 3*(k+1)-1 by omega,Nat.cast_sub (by omega : 2 ≤ 3*(k+1))] at h₂
  unfold optimum
  rw [if_neg (by omega)]
  unfold tent turn
  push_cast at h₁ h₂ ⊢
  by_cases b : 5*k+3 ≤ n
  · rw [max_eq_left (by omega : 5*(k:ℤ)+3 ≤ n),max_eq_left]
    · linarith only [h₁]
    · have l : 0 ≤ (n:ℤ)-(5*k+3) := by omega
      linarith only [h₁,h₂,mul_nonneg (Int.natCast_nonneg k) l]
  · rw [max_eq_right (by omega : (n:ℤ) ≤ 5*k+3),max_eq_right]
    · linarith only [h₂]
    · have l : 0 ≤ 5*(k:ℤ)+3-n := by omega
      linarith only [h₁,h₂,mul_nonneg (Int.natCast_nonneg k) l]

theorem optimum_upper (hm : 1 ≤ m) (hg : Complete G S) (hn : ¬Has G S m) :
    ((colors G S).card : ℤ) ≤ optimum m S.card := by
  by_cases small : S.card+1 < 3*m
  · rw [optimum,if_pos small]
    have := total_pairs G S
    have h : (colors G S).card ≤ (edges G S).card := card_image_le
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have h := complete_bound G hg (card_pos.mp (by omega)) hn
  rw [two_lines (by omega)] at h
  unfold score at h
  rw [no_holes G hg] at h
  change _ ≤ optimum (k+1) S.card
  omega

theorem optimum_attained (m n : ℕ) (hm : 1 ≤ m) :
    ∃ F : Graph ℕ, Complete F (range n) ∧ ¬ Has F (range n) m ∧
      ((colors F (range n)).card : ℤ) = optimum m n := by
  unfold optimum
  split
  next small =>
    refine ⟨cliqueGraph n,fun _ _ _ _ h => h,?_,?_⟩
    · rintro ⟨H,hp⟩
      have h := card_le_card (pack_sub _ hp)
      rw [pack_size _ hp,card_range] at h
      omega
    · by_cases p : n = 0
      · subst n; simp [colors,edges,pairs]
      rw [clique_count (by omega) le_rfl,Nat.sub_self,add_zero]
  next h =>
    rcases le_total ((m:ℤ)*n - ((m+1).choose 2 : ℕ))
        ((((3*m-1).choose 2 : ℕ) : ℤ) + n - (3*(m:ℤ)-1)) with h₁|h₁
    · rw [max_eq_right h₁]
      obtain ⟨F,hF,free,hc,_⟩ := clique_obstruction (n := n) hm (by omega)
      refine ⟨F,hF,free,?_⟩
      rw [hc,Nat.cast_add,Nat.cast_sub (by omega : 3*m-1 ≤ n)]
      omega
    · rw [max_eq_left h₁]
      obtain ⟨F,hF,hc,free⟩ := sharp (n := n) hm (by omega)
      refine ⟨F,hF,free,?_⟩
      have hh : ((colors F (range n)).card : ℤ)*2 + (m:ℤ)*(m+1) = 2*(m:ℤ)*n := by
        exact_mod_cast hc
      linarith only [hh,choose_double m]

end Pack

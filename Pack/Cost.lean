import Pack.Charge
import Pack.Minimum

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V] (G : Graph V)
  {S W H : Finset V} {a b c v : V} {k r : ℕ} {t : ℤ}

noncomputable def rowLimit (k r : ℕ) (t : ℤ) : ℤ :=
  min (3*(k:ℤ)+r-1) (max (3*(k:ℤ)) (4*(k:ℤ)+2-t))

theorem row_limit (hn : ¬Has G S (k+1)) (hr : Width G S r) (hv : v ∈ S)
    (hp : Packing G S k H) (nv : v ∉ H) (hw : W ⊆ S) (nw : ¬ H ⊆ W)
    {I : Finset ℕ} (hi : ∀ y ∈ S, G.adj v y → y ∉ W → G.col v y ∈ I)
    (hl : ∀ x ∈ S, t ≤ inside G S x) :
    ((fresh G W v \ I).card : ℤ) - (gap G S v).card ≤ rowLimit k r t := by
  apply le_min
  · obtain ⟨X,hX,he⟩ := star_select G W v
    have ind : Indep G (X \ H) := by
      intro x hx y hy adj
      obtain ⟨mx,nx⟩ := mem_sdiff.mp hx
      obtain ⟨my,ny⟩ := mem_sdiff.mp hy
      exact hn ⟨_,hp.add hv (hw (hX.1 mx)) (hw (hX.1 my)) nv nx ny
        (star_pair G hX mx my adj)⟩
    have c1 := hr _ (sdiff_subset.trans (hX.1.trans hw)) ind
    have c2 : (X ∩ H).card < H.card := card_lt_card
      ⟨inter_subset_right, fun h => nw (h.trans (inter_subset_left.trans hX.1))⟩
    have := card_sdiff_add_card_inter X H
    have := pack_size G hp
    have := card_le_card (sdiff_subset : fresh G W v \ I ⊆ fresh G W v)
    omega
  · have ht : ∀ x ∈ S, 2 * min t ((k:ℤ)+2) ≤ 2 * (score G S - score G (S.erase x)) := by
      intro x hx
      rw [lost_eq G hx]
      have := hl x hx
      omega
    have := capacity G hn hv hw hp nv nw hi (by omega) ht
    omega

theorem pivot_cost (hn : ¬ Has G S (k+1)) (hr : Width G S r)
    (ha : a ∈ S) (hl : ∀ x ∈ S, inside G S a ≤ inside G S x) (low : 2 ≤ inside G S a)
    (packs : ∀ v ∈ S, Has G (S.erase v) k) :
    ∃ b ∈ S, ∃ c ∈ S, Tri G a b c ∧
      score G S - score G (S \ {a,b,c}) ≤ inside G S a +
        (if (r:ℤ) < inside G S a then 1 else 2) + 2*rowLimit k r (inside G S a) := by
  obtain ⟨b,hb,c,hc,ht,h₁,h₂⟩ := pivot G hr ha (fun x hx => low.trans (hl x hx))
  let W := S \ {a,b,c}
  let I := ({G.col a b,G.col a c,G.col b c} : Finset ℕ)
  have hrow (v : V) (hv : v ∈ S) (m : v ∈ ({a,b,c} : Finset V)) :
      ((fresh G W v \ I).card : ℤ) - (gap G S v).card ≤ rowLimit k r (inside G S a) := by
    obtain ⟨H,hp⟩ := packs v hv
    have hp' := enlarge G hp (erase_subset _ _)
    have nv : v ∉ H := fun h => (mem_erase.mp (pack_sub G hp h)).1 rfl
    have nw : ¬ H ⊆ W := by
      intro sub
      have out (z : V) (hz : z ∈ ({a,b,c} : Finset V)) : z ∉ H :=
        fun mh => (mem_sdiff.mp (sub mh)).2 hz
      exact hn ⟨_,hp'.add ha hb hc (out a (by simp)) (out b (by simp)) (out c (by simp)) ht⟩
    refine row_limit G hn hr hv hp' nv sdiff_subset nw ?_ hl
    intro y hy had h
    have m' : y ∈ ({a,b,c} : Finset V) := by
      by_contra e
      exact h (mem_sdiff.mpr ⟨hy,e⟩)
    simp only [mem_insert,mem_singleton] at m m'
    rcases m with rfl|rfl|rfl <;> rcases m' with rfl|rfl|rfl
    all_goals first | exact (G.loop _ had).elim | simp [I,G.flip]
  refine ⟨b,hb,c,hc,ht,?_⟩
  have u := hrow b hb (by simp)
  have w := hrow c hc (by simp)
  have d := charge G ha hb hc ht h₁ h₂ (show W = _ from rfl) I rfl
  unfold W at *
  omega

end Pack

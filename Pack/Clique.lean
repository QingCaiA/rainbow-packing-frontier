import Pack.Packing

/-!
The large rainbow clique from the first construction of Wu, Zhang, Li
and Xiao (arXiv:2201.03424). Each subsequent vertex adds a single colour.
A triangle using any such vertex has two equal edges, so the obstruction
works even when different triangles are allowed to reuse colours.
-/

namespace Pack
open Finset
open scoped Classical

noncomputable def cliqueGraph (p : ℕ) : Graph ℕ where
  adj x y := x ≠ y
  symm h := Ne.symm h
  loop _ := not_not.mpr rfl
  col x y := Nat.pair (max x y) (if max x y < p then min x y else 0)
  flip x y := by rw [min_comm x y, max_comm x y]

private lemma clique_base (p : ℕ) :
    (colors (cliqueGraph p) (range p)).card = p.choose 2 := by
  have h : Set.InjOn (fun e : ℕ × ℕ => (cliqueGraph p).col e.1 e.2)
      ↑(edges (cliqueGraph p) (range p)) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd e
    have h1 := (mem_filter.mp (mem_filter.mp hab).1)
    have h2 := (mem_filter.mp (mem_filter.mp hcd).1)
    simp only [mem_product,mem_range] at h1 h2
    simp only [cliqueGraph,max_eq_right h1.2.le,max_eq_right h2.2.le,
      if_pos h1.1.2,if_pos h2.1.2,min_eq_left h1.2.le,min_eq_left h2.2.le,
      Nat.pair_eq_pair] at e
    exact Prod.ext e.2 e.1
  have cnt := total_pairs (cliqueGraph p) (range p)
  have comp : Complete (cliqueGraph p) (range p) := fun _ _ _ _ ne => ne
  rw [no_holes _ comp, add_zero, card_range] at cnt
  rw [colors, card_image_of_injOn h]
  exact cnt

private lemma clique_next {p n : ℕ} (hp : 1 ≤ p) (hn : p ≤ n) :
    (colors (cliqueGraph p) (range (n+1))).card =
      (colors (cliqueGraph p) (range n)).card + 1 := by
  let G := cliqueGraph p
  have eq : colors G (range (n+1)) = insert (Nat.pair n 0) (colors G (range n)) := by
    ext i
    rw [mem_insert, mem_colors, mem_colors]
    constructor
    · rintro ⟨x,hx,y,hy,hxy,rfl⟩
      rw [mem_range] at hx hy
      by_cases e : max x y = n
      · left
        simp only [G,cliqueGraph,e, if_neg (not_lt.mpr hn)]
      exact Or.inr ⟨x,mem_range.mpr (by omega),y,mem_range.mpr (by omega),hxy,rfl⟩
    · rintro (rfl | ⟨x,hx,y,hy,hxy,rfl⟩)
      · refine ⟨0,mem_range.mpr (by omega),n,mem_range.mpr (by omega),
          (show 0 ≠ n by omega),?_⟩
        simp [G,cliqueGraph,not_lt.mpr hn]
      · rw [mem_range] at hx hy
        exact ⟨x,mem_range.mpr (by omega),y,mem_range.mpr (by omega),hxy,rfl⟩
  have new : Nat.pair n 0 ∉ colors G (range n) := by
    rw [mem_colors]
    rintro ⟨x,hx,y,hy,_,e⟩
    rw [mem_range] at hx hy
    simp only [G,cliqueGraph,Nat.pair_eq_pair] at e
    omega
  exact congrArg Finset.card eq |>.trans (card_insert_of_not_mem new)

theorem clique_count {p n : ℕ} (hp : 1 ≤ p) (hn : p ≤ n) :
    (colors (cliqueGraph p) (range n)).card = p.choose 2 + (n-p) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using clique_base p
  | succ n hn ih => rw [clique_next hp hn, ih]; omega

private lemma clique_only {p x y z : ℕ} (h : Tri (cliqueGraph p) x y z) :
    x < p ∧ y < p ∧ z < p := by
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := h
  simp only [cliqueGraph,Ne,Nat.pair_eq_pair] at h₁ h₂ h₃
  split_ifs at h₁ h₂ h₃ <;> omega

private lemma clique_sub {p k : ℕ} {S H : Finset ℕ}
    (h : Packing (cliqueGraph p) S k H) : H ⊆ range p := by
  induction h with
  | nil => exact empty_subset _
  | add _ _ _ _ _ _ _ ht ih =>
    obtain ⟨a,b,c⟩ := clique_only ht
    exact insert_subset (mem_range.mpr a)
      (insert_subset (mem_range.mpr b) (insert_subset (mem_range.mpr c) ih))

theorem clique_obstruction {m n : ℕ} (hm : 1 ≤ m) (hn : 3*m-1 ≤ n) :
    ∃ G : Graph ℕ, Complete G (range n) ∧ ¬Has G (range n) m ∧
      (colors G (range n)).card = (3*m-1).choose 2 + (n-(3*m-1)) ∧
      ((colors G (range n)).card : ℤ) - ((m:ℤ)*n - ((m+1).choose 2 : ℕ)) =
        ((m:ℤ)-1)*(5*(m:ℤ)-2-n) := by
  have cnt := clique_count (by omega : 1 ≤ 3*m-1) hn
  refine ⟨cliqueGraph (3*m-1),fun _ _ _ _ ne => ne,?_,cnt,?_⟩
  · rintro ⟨H,h⟩
    have bound := card_le_card (clique_sub h)
    rw [pack_size _ h,card_range] at bound
    omega
  · rw [cnt, Nat.cast_add, Nat.cast_sub hn]
    have a := choose_double (3*m-2)
    rw [show 3*m-2+1 = 3*m-1 by omega,Nat.cast_sub (by omega : 2 ≤ 3*m)] at a
    rw [Nat.cast_sub (by omega : 1 ≤ 3*m)]
    push_cast at a ⊢
    linarith only [a,choose_double m]

end Pack

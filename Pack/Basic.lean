import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Pack
open Finset
variable {V : Type*} [LinearOrder V]

structure Graph (V : Type*) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loop : ∀ x, ¬ adj x x
  col : V → V → ℕ
  flip : ∀ x y, col x y = col y x

variable (G : Graph V)
open scoped Classical
noncomputable section

noncomputable def pairs (S : Finset V) : Finset (V × V) :=
  (S ×ˢ S).filter fun e => e.1 < e.2

noncomputable def edges (S : Finset V) : Finset (V × V) :=
  (pairs S).filter fun e => G.adj e.1 e.2

noncomputable def holes (S : Finset V) : Finset (V × V) :=
  (pairs S).filter fun e => ¬ G.adj e.1 e.2

noncomputable def colors (S : Finset V) : Finset ℕ :=
  (edges G S).image fun e => G.col e.1 e.2

noncomputable def score (S : Finset V) : ℤ := ((colors G S).card : ℤ) - (holes G S).card

noncomputable def gap (S : Finset V) (x : V) : Finset V :=
  S.filter fun y => y ≠ x ∧ ¬G.adj x y

def Tri (x y z : V) : Prop :=
  G.adj x y ∧ G.adj x z ∧ G.adj y z ∧
  G.col x y ≠ G.col x z ∧ G.col x y ≠ G.col y z ∧ G.col x z ≠ G.col y z

inductive Packing : Finset V → ℕ → Finset V → Prop
  | nil (S) : Packing S 0 ∅
  | add {S m H x y z} : Packing S m H → x ∈ S → y ∈ S → z ∈ S →
    x ∉ H → y ∉ H → z ∉ H → Tri G x y z →
    Packing S (m+1) (insert x (insert y (insert z H)))

def Has (S : Finset V) (m : ℕ) : Prop := ∃ H, Packing G S m H

def Complete (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.adj x y

def Indep (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, ¬G.adj x y

omit [LinearOrder V] in
theorem distinct {x y : V} (h : G.adj x y) : x ≠ y := by
  rintro rfl
  exact G.loop _ h

theorem mem_colors {S : Finset V} {c : ℕ} :
    c ∈ colors G S ↔ ∃ x ∈ S, ∃ y ∈ S, G.adj x y ∧ G.col x y = c := by
  simp only [colors, mem_image, edges, mem_filter, pairs, mem_product]
  constructor
  · rintro ⟨⟨x,y⟩, ⟨⟨⟨hx,hy⟩,_⟩,ha⟩,hc⟩
    exact ⟨x,hx,y,hy,ha,hc⟩
  · rintro ⟨x,hx,y,hy,ha,hc⟩
    rcases lt_or_gt_of_ne (distinct G ha) with h|h
    · exact ⟨(x,y), ⟨⟨⟨hx,hy⟩,h⟩,ha⟩,hc⟩
    · exact ⟨(y,x), ⟨⟨⟨hy,hx⟩,h⟩,G.symm ha⟩,(G.flip y x).trans hc⟩

end
end Pack

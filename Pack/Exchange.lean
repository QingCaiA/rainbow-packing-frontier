import Pack.Basic

namespace Pack
open Finset
variable {V : Type*} [LinearOrder V]

private lemma insertCost (A H : Finset V) (a : V) :
    (A ∩ insert a H).card ≤ (A ∩ H).card + (if a ∈ A then 1 else 0) := by
  by_cases h : a ∈ A
  · rw [inter_insert_of_mem h, if_pos h]
    exact card_insert_le _ _
  · rw [inter_insert_of_not_mem h, if_neg h, Nat.add_zero]

private lemma threeCost (A H : Finset V) (a b c : V) :
    (A ∩ insert a (insert b (insert c H))).card ≤ (A ∩ H).card +
      ((if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0) + (if c ∈ A then 1 else 0)) := by
  have h₁ := insertCost A (insert b (insert c H)) a
  have h₂ := insertCost A (insert c H) b
  have h₃ := insertCost A H c
  omega

/-- At least five of the six incidences suffice to assign distinct roles. -/
private lemma chooseRoles (A B : Finset V) (a b c : V)
    (h : 4 < ((if a ∈ A then 1 else 0) + (if b ∈ A then 1 else 0) + (if c ∈ A then 1 else 0)) +
      ((if a ∈ B then 1 else 0) + (if b ∈ B then 1 else 0) + (if c ∈ B then 1 else 0))) :
    (a ∈ A ∧ b ∈ A ∧ c ∈ B) ∨ (a ∈ A ∧ c ∈ A ∧ b ∈ B) ∨ (b ∈ A ∧ c ∈ A ∧ a ∈ B) := by
  split_ifs at h <;> first
    | exact Or.inl ⟨by assumption, by assumption, by assumption⟩
    | exact Or.inr (Or.inl ⟨by assumption, by assumption, by assumption⟩)
    | exact Or.inr (Or.inr ⟨by assumption, by assumption, by assumption⟩)
    | omega

variable (G : Graph V) {S H A B : Finset V} {k : ℕ} {v x u : V}

private lemma replaceOne (hp : Packing G S k H)
    (hv : v ∈ S) (hx : x ∈ S) (hu : u ∈ S)
    (hvh : v ∉ H) (hxh : x ∉ H) (huh : u ∉ H)
    (hvx : v ≠ x) (hxu : x ≠ u)
    (a b c : V) (has : a ∈ S) (hbs : b ∈ S) (hcs : c ∈ S)
    (hah : a ∉ H) (hbh : b ∉ H) (hch : c ∉ H)
    (hva : v ≠ a) (hvb : v ≠ b) (hua : u ≠ a) (hub : u ≠ b)
    (hxc : x ≠ c) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : Tri G x a b) (hvb' : Tri G v u c) :
    Packing G S (k+1+1) (insert v (insert x (insert u (insert a (insert b (insert c H)))))) := by
  have h₁ := hp.add hx has hbs hxh hah hbh hxa
  have h₂ := h₁.add hv hu hcs (by simp [hvx, hva, hvb, hvh])
    (by simp [Ne.symm hxu, hua, hub, huh])
    (by simp [Ne.symm hxc, Ne.symm hac, Ne.symm hbc, hch]) hvb'
  simpa only [insert_comm] using h₂

private lemma exchangeOr (hp : Packing G S k H)
    (hv : v ∈ S) (hx : x ∈ S) (hu : u ∈ S)
    (hvh : v ∉ H) (hxh : x ∉ H) (huh : u ∉ H)
    (hvx : v ≠ x) (hxu : x ≠ u)
    (ha : ∀ a ∈ A, ∀ b ∈ A, G.adj a b → Tri G x a b)
    (hb : ∀ a ∈ B, Tri G v u a) :
    (A ∩ H).card + (B ∩ H).card ≤ 4*k ∨
      Packing G S (k+1) (insert v (insert x (insert u H))) := by
  induction hp with
  | nil => left; simp
  | @add k H a b c hp has hbs hcs hah hbh hch ht ih =>
    simp only [mem_insert, not_or] at hvh hxh huh
    obtain ⟨hva, hvb, hvc, hvh⟩ := hvh
    obtain ⟨hxa, hxb, hxc, hxh⟩ := hxh
    obtain ⟨hua, hub, huc, huh⟩ := huh
    rcases ih hvh hxh huh with h | h
    · by_cases hs : (A ∩ insert a (insert b (insert c H))).card +
          (B ∩ insert a (insert b (insert c H))).card ≤ 4*(k+1)
      · exact Or.inl hs
      right
      have h₁ := threeCost A H a b c
      have h₂ := threeCost B H a b c
      have hab := distinct G ht.1
      have hac := distinct G ht.2.1
      have hbc := distinct G ht.2.2.1
      have hr := replaceOne G hp hv hx hu hvh hxh huh hvx hxu
      rcases chooseRoles A B a b c (by omega) with ⟨ai, bi, ci⟩ | ⟨ai, ci, bi⟩ | ⟨bi, ci, ai⟩
      · exact hr a b c has hbs hcs hah hbh hch hva hvb hua hub hxc hac hbc
          (ha a ai b bi ht.1) (hb c ci)
      · simpa only [insert_comm] using hr a c b has hcs hbs hah hch hbh hva hvc hua huc hxb hab
          (Ne.symm hbc) (ha a ai c ci ht.2.1) (hb b bi)
      · simpa only [insert_comm] using hr b c a hbs hcs has hbh hch hah hvb hvc hub huc hxa
          (Ne.symm hab) (Ne.symm hac) (ha b bi c ci ht.2.2.1) (hb a ai)
    · right
      have h' := h.add has hbs hcs
        (by simp [Ne.symm hva, Ne.symm hxa, Ne.symm hua, hah])
        (by simp [Ne.symm hvb, Ne.symm hxb, Ne.symm hub, hbh])
        (by simp [Ne.symm hvc, Ne.symm hxc, Ne.symm huc, hch]) ht
      simpa only [insert_comm] using h'

/-- For a maximum packing, two sets of replacement candidates have at most
four incidences per packed triangle, counting their overlap twice. -/
theorem exchange (hp : Packing G S k H) (hn : ¬ Has G S (k+1))
    (hv : v ∈ S) (hx : x ∈ S) (hu : u ∈ S)
    (hvh : v ∉ H) (hxh : x ∉ H) (huh : u ∉ H)
    (hvx : v ≠ x) (_hvu : v ≠ u) (hxu : x ≠ u)
    (ha : ∀ a ∈ A, ∀ b ∈ A, G.adj a b → Tri G x a b)
    (hb : ∀ a ∈ B, Tri G v u a) :
    (A ∩ H).card + (B ∩ H).card ≤ 4*k := by
  -- Any actual replacement using B already certifies that v and u are distinct.
  rcases exchangeOr G hp hv hx hu hvh hxh huh hvx hxu ha hb with h | h
  · exact h
  · exact (hn ⟨_, h⟩).elim

end Pack

import Pack.Stars

/-!
Four uncovered vertices supply two possible pairs and four possible singletons.
The missing case in a bound using only the sum of two role counts is a full
singleton row opposite a single common target of the pair.
-/

namespace Pack
open Finset
variable {V : Type*} [LinearOrder V]

private noncomputable def hits (R : Finset V) (a b c : V) : ℕ :=
  (if a ∈ R then 1 else 0) + (if b ∈ R then 1 else 0) + (if c ∈ R then 1 else 0)

private lemma cost₄ (R H : Finset V) (a b c : V) :
    (R ∩ insert a (insert b (insert c H))).card ≤ (R ∩ H).card + hits R a b c := by
  have one (T : Finset V) (v : V) :
      (R ∩ insert v T).card ≤ (R ∩ T).card + (if v ∈ R then 1 else 0) := by
    by_cases h : v ∈ R
    · rw [inter_insert_of_mem h, if_pos h]
      exact card_insert_le _ _
    · rw [inter_insert_of_not_mem h, if_neg h, Nat.add_zero]
  have h₁ := one (insert b (insert c H)) a
  have h₂ := one (insert c H) b
  have h₃ := one H c
  unfold hits
  omega

private def balance (p q r : ℕ) : Prop :=
  r ≤ 3 ∧ (r = 3 → p+q ≤ 3) ∧ (p+q = 6 → r ≤ 1)

private lemma count₄ (p q r s : ℕ)
    (ha : balance r s p) (hb : balance r s q) (hc : balance p q r) (hd : balance p q s) :
    p+q+r+s ≤ 8 := by
  unfold balance at *
  omega

private lemma numerical (P Q R : Finset V) (a b c : V)
    (ha : b ∈ R → c ∈ R → a ∈ P → a ∈ Q → False)
    (hb : a ∈ R → c ∈ R → b ∈ P → b ∈ Q → False)
    (hc : a ∈ R → b ∈ R → c ∈ P → c ∈ Q → False) :
    balance (hits P a b c) (hits Q a b c) (hits R a b c) := by
  have full (T : Finset V) : hits T a b c = 3 → a ∈ T ∧ b ∈ T ∧ c ∈ T := by
    unfold hits
    split_ifs <;> intro h <;> first | omega | exact ⟨by assumption, by assumption, by assumption⟩
  have cap (T : Finset V) : hits T a b c ≤ 3 := by unfold hits; split_ifs <;> decide
  refine ⟨cap R, ?_, ?_⟩
  · intro h
    obtain ⟨ar,br,cr⟩ := full R h
    have one (t : V) (ht : t ∈ P → t ∈ Q → False) :
        (if t ∈ P then 1 else 0) + (if t ∈ Q then 1 else 0) ≤ 1 := by
      split_ifs <;> first | decide | exact (ht (by assumption) (by assumption)).elim
    have h₁ := one a (ha br cr)
    have h₂ := one b (hb ar cr)
    have h₃ := one c (hc ar br)
    unfold hits
    omega
  · intro h
    have hp := cap P
    have hq := cap Q
    obtain ⟨ap,bp,cp⟩ := full P (by omega)
    obtain ⟨aq,bq,cq⟩ := full Q (by omega)
    unfold hits
    split_ifs <;> first
      | decide
      | exact (ha (by assumption) (by assumption) ap aq).elim
      | exact (hb (by assumption) (by assumption) bp bq).elim
      | exact (hc (by assumption) (by assumption) cp cq).elim

variable (G : Graph V) {S H A B C D : Finset V} {k : ℕ} {x y z w a b c : V}

private def blocked (S : Finset V) (k : ℕ) (H : Finset V) (x y z : V) : Prop :=
  ¬ Packing G S (k+1) (insert x (insert y (insert z H)))

private lemma restrict₄ (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (na : a ∉ H) (nb : b ∉ H) (nc : c ∉ H) (ht : Tri G a b c)
    (nx : x ∉ insert a (insert b (insert c H)))
    (ny : y ∉ insert a (insert b (insert c H)))
    (nz : z ∉ insert a (insert b (insert c H)))
    (h : blocked G S (k+1) (insert a (insert b (insert c H))) x y z) :
    blocked G S k H x y z := by
  intro hp
  simp only [mem_insert,not_or] at nx ny nz
  have h' := hp.add ha hb hc
    (by simp [Ne.symm nx.1,Ne.symm ny.1,Ne.symm nz.1,na])
    (by simp [Ne.symm nx.2.1,Ne.symm ny.2.1,Ne.symm nz.2.1,nb])
    (by simp [Ne.symm nx.2.2.1,Ne.symm ny.2.2.1,Ne.symm nz.2.2.1,nc]) ht
  apply h
  simpa only [insert_comm] using h'

private lemma oneSide₄ (hp : Packing G S k H) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (nx : x ∉ insert a (insert b (insert c H)))
    (ny : y ∉ insert a (insert b (insert c H)))
    (nz : z ∉ insert a (insert b (insert c H))) (xz : x ≠ z) (yz : y ≠ z)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (na : a ∉ H) (nb : b ∉ H) (nc : c ∉ H) (ht : Tri G a b c)
    (h : blocked G S (k+1) (insert a (insert b (insert c H))) x y z)
    (hxy : ∀ t ∈ A, t ∈ B → Tri G x y t)
    (hr : ∀ u ∈ C, ∀ v ∈ C, G.adj u v → Tri G z u v) :
    balance (hits A a b c) (hits B a b c) (hits C a b c) := by
  simp only [mem_insert,not_or] at nx ny nz
  have replace (u v t : V) (hu : u ∈ S) (hv : v ∈ S) (hs : t ∈ S)
      (nu : u ∉ H) (nv : v ∉ H) (nt : t ∉ H) (xu : x ≠ u) (xv : x ≠ v)
      (yu : y ≠ u) (yv : y ≠ v) (zt : z ≠ t) (ut : u ≠ t) (vt : v ≠ t)
      (e : G.adj u v) (cu : u ∈ C) (cv : v ∈ C) (at' : t ∈ A) (bt : t ∈ B) :
      Packing G S (k+1+1) (insert x (insert y (insert z (insert u (insert v (insert t H)))))) := by
    have h₁ := hp.add hz hu hv nz.2.2.2 nu nv (hr _ cu _ cv e)
    have h₂ := h₁.add hx hy hs (by simp [xz,xu,xv,nx.2.2.2])
      (by simp [yz,yu,yv,ny.2.2.2]) (by simp [Ne.symm zt,Ne.symm ut,Ne.symm vt,nt])
      (hxy _ at' bt)
    simpa only [insert_comm] using h₂
  have ab := distinct G ht.1
  have ac := distinct G ht.2.1
  have bc := distinct G ht.2.2.1
  apply numerical
  · intro br cr ap aq
    apply h
    simpa only [insert_comm] using replace b c a hb hc ha nb nc na nx.2.1 nx.2.2.1
      ny.2.1 ny.2.2.1 nz.1 ab.symm ac.symm ht.2.2.1 br cr ap aq
  · intro ar cr bp bq
    apply h
    simpa only [insert_comm] using replace a c b ha hc hb na nc nb nx.1 nx.2.2.1
      ny.1 ny.2.2.1 nz.2.1 ab bc.symm ht.2.1 ar cr bp bq
  · intro ar br cp cq
    exact h (replace a b c ha hb hc na nb nc nx.1 nx.2.1 ny.1 ny.2.1 nz.2.2.1
      ac bc ht.1 ar br cp cq)

private lemma fourBound (hp : Packing G S k H)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (nx : x ∉ H) (ny : y ∉ H) (nz : z ∉ H) (nw : w ∉ H)
    (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w)
    (ha : ∀ a ∈ A, ∀ b ∈ A, G.adj a b → Tri G x a b)
    (hb : ∀ a ∈ B, ∀ b ∈ B, G.adj a b → Tri G y a b)
    (hc : ∀ a ∈ C, ∀ b ∈ C, G.adj a b → Tri G z a b)
    (hd : ∀ a ∈ D, ∀ b ∈ D, G.adj a b → Tri G w a b)
    (hab : ∀ t ∈ A, t ∈ B → Tri G x y t)
    (hcd : ∀ t ∈ C, t ∈ D → Tri G z w t)
    (bx : blocked G S k H z w x) (by' : blocked G S k H z w y)
    (bz : blocked G S k H x y z) (bw : blocked G S k H x y w) :
    (A ∩ H).card + (B ∩ H).card + (C ∩ H).card + (D ∩ H).card ≤ 8*k := by
  induction hp with
  | nil => simp
  | @add k H a b c hp sa sb sc na nb nc ht ih =>
    have sub : H ⊆ insert a (insert b (insert c H)) := by intro v hv; simp [hv]
    have step := ih (fun h => nx (sub h)) (fun h => ny (sub h)) (fun h => nz (sub h))
      (fun h => nw (sub h))
      (restrict₄ G sa sb sc na nb nc ht nz nw nx bx)
      (restrict₄ G sa sb sc na nb nc ht nz nw ny by')
      (restrict₄ G sa sb sc na nb nc ht nx ny nz bz)
      (restrict₄ G sa sb sc na nb nc ht nx ny nw bw)
    have localSum := count₄ _ _ _ _
      (oneSide₄ G hp hz hw hx nz nw nx xz.symm xw.symm sa sb sc na nb nc ht bx hcd ha)
      (oneSide₄ G hp hz hw hy nz nw ny yz.symm yw.symm sa sb sc na nb nc ht by' hcd hb)
      (oneSide₄ G hp hx hy hz nx ny nz xz yz sa sb sc na nb nc ht bz hab hc)
      (oneSide₄ G hp hx hy hw nx ny nw xw yw sa sb sc na nb nc ht bw hab hd)
    have a₁ := cost₄ A H a b c
    have a₂ := cost₄ B H a b c
    have a₃ := cost₄ C H a b c
    have a₄ := cost₄ D H a b c
    omega

/-- Each packed triangle accommodates at most eight incidences of four
rows when the two prescribed pairs can use their common targets. -/
theorem four_rows (hp : Packing G S k H) (hn : ¬ Has G S (k+1))
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (nx : x ∉ H) (ny : y ∉ H) (nz : z ∉ H) (nw : w ∉ H)
    (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w)
    (ha : ∀ a ∈ A, ∀ b ∈ A, G.adj a b → Tri G x a b)
    (hb : ∀ a ∈ B, ∀ b ∈ B, G.adj a b → Tri G y a b)
    (hc : ∀ a ∈ C, ∀ b ∈ C, G.adj a b → Tri G z a b)
    (hd : ∀ a ∈ D, ∀ b ∈ D, G.adj a b → Tri G w a b)
    (hab : ∀ t ∈ A, t ∈ B → Tri G x y t)
    (hcd : ∀ t ∈ C, t ∈ D → Tri G z w t) :
    (A ∩ H).card + (B ∩ H).card + (C ∩ H).card + (D ∩ H).card ≤ 8*k := by
  exact fourBound G hp hx hy hz hw nx ny nz nw xz xw yz yw ha hb hc hd hab hcd
    (fun h => hn ⟨_,h⟩) (fun h => hn ⟨_,h⟩) (fun h => hn ⟨_,h⟩) (fun h => hn ⟨_,h⟩)

end Pack

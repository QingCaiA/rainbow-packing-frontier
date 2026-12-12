import Pack.Defect

namespace Pack
open Finset
open scoped Classical
variable {V : Type*} [LinearOrder V]

private lemma transpose_hits (U H : Finset V) (A : V → Finset V) :
    (∑ x ∈ U, (A x ∩ H).card) = ∑ a ∈ H, (U.filter fun x => a ∈ A x).card := by
  calc
    _ = ∑ x ∈ U, ∑ a ∈ H, if a ∈ A x then 1 else (0:ℕ) := by
      apply sum_congr rfl
      intro x _
      rw [sum_boole, filter_mem_eq_inter, inter_comm, Nat.cast_id]
    _ = _ := by rw [sum_comm]; simp only [sum_boole, Nat.cast_id]

variable (G : Graph V) {S U H L : Finset V} {k r : ℕ}

omit [LinearOrder V] in
private lemma force_edge (hi : ∀ I ⊆ U, Indep G I → I.card ≤ r)
    {I : Finset V} (sub : I ⊆ U) (big : r < I.card) :
    ∃ x ∈ I, ∃ y ∈ I, G.adj x y := by
  by_contra h
  exact (not_le.mpr big) (hi _ sub (fun x hx y hy e => h ⟨x,hx,y,hy,e⟩))

private lemma two_columns (hp : Packing G S k H)
    (hn : ∀ R ⊆ U ∪ L, ¬ Packing G S (k+1+1) R)
    (hus : U ⊆ S) (dis : Disjoint U L) (hl : H ⊆ L)
    (hi : ∀ I ⊆ U, Indep G I → I.card ≤ r)
    (A : V → Finset V)
    (ht : ∀ x ∈ U, ∀ y ∈ U, G.adj x y → ∀ a ∈ A x, a ∈ A y → Tri G x y a)
    (a b : V) (sa : a ∈ S) (sb : b ∈ S) (la : a ∈ L) (lb : b ∈ L)
    (na : a ∉ H) (nb : b ∉ H) (ab : a ≠ b)
    (big : r + 2 < (U.filter fun x => a ∈ A x).card) :
    (U.filter fun x => b ∈ A x).card ≤ r := by
  by_contra small
  obtain ⟨x,hx,y,hy,hxy⟩ := force_edge G hi (filter_subset _ U) (lt_of_not_ge small)
  obtain ⟨xu,xb⟩ := mem_filter.mp hx
  obtain ⟨yu,yb⟩ := mem_filter.mp hy
  let I := U.filter fun z => a ∈ A z
  have hh : r < ((I.erase x).erase y).card := by
    have h₁ := le_card_sdiff ({x,y} : Finset V) I
    have h₂ : ({x,y} : Finset V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    rw [sdiff_insert,sdiff_singleton_eq_erase,erase_right_comm] at h₁
    change r + 2 < I.card at big
    omega
  have sub : (I.erase x).erase y ⊆ U :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (filter_subset _ _))
  obtain ⟨z,hz,w,hw,hzw⟩ := force_edge G hi sub hh
  simp only [I,mem_erase,mem_filter] at hz hw
  obtain ⟨zy,zx,zu,za⟩ := hz
  obtain ⟨wy,wx,wu,wa⟩ := hw
  have out (t : V) (h : t ∈ U) : t ∉ H := fun e => disjoint_left.mp dis h (hl e)
  have ne (t : V) (h : t ∈ U) (v : V) (m : v ∈ L) : t ≠ v :=
    fun e => disjoint_left.mp dis h (e.symm ▸ m)
  have p₁ := hp.add (hus xu) (hus yu) sb (out x xu) (out y yu) nb (ht x xu y yu hxy b xb yb)
  have p₂ := p₁.add (hus zu) (hus wu) sa
    (by simp [zx,zy,ne z zu b lb,out z zu])
    (by simp [wx,wy,ne w wu b lb,out w wu])
    (by simp [(ne x xu a la).symm,(ne y yu a la).symm,ab,na]) (ht z zu w wu hzw a za wa)
  apply hn _ _ p₂
  exact insert_subset (mem_union_left _ zu) (insert_subset (mem_union_left _ wu)
    (insert_subset (mem_union_right _ la) (insert_subset (mem_union_left _ xu)
      (insert_subset (mem_union_left _ yu) (insert_subset (mem_union_right _ lb)
        (hl.trans subset_union_right))))))

private lemma column_sum (hp : Packing G S k H)
    (hus : U ⊆ S) (dis : Disjoint U H)
    (hi : ∀ I ⊆ U, Indep G I → I.card ≤ r)
    (A : V → Finset V)
    (ht : ∀ x ∈ U, ∀ y ∈ U, G.adj x y → ∀ a ∈ A x, a ∈ A y → Tri G x y a)
    (hn : ∀ R ⊆ U ∪ H, ¬Packing G S (k+1) R)
    (budget : ℕ) (hb : U.card + 2*r ≤ budget)
    (hs : U.card + 2*(r+2) ≤ budget ∨ 3*(r+2) ≤ budget) :
    (∑ a ∈ H, (U.filter fun x => a ∈ A x).card) ≤ k * budget := by
  induction hp with
  | nil => simp
  | @add k H a b c hp sa sb sc na nb nc tri ih =>
    let L := insert a (insert b (insert c H))
    have sub : H ⊆ L := by intro t h; simp [L,h]
    have la : a ∈ L := by simp [L]
    have lb : b ∈ L := by simp [L]
    have lc : c ∈ L := by simp [L]
    have hn' : ∀ R ⊆ U ∪ H, ¬Packing G S (k+1) R := by
      intro R hr p
      have outside (v : V) (m : v ∈ L) (n : v ∉ H) : v ∉ R := by
        intro hv
        exact disjoint_left.mp dis ((mem_union.mp (hr hv)).resolve_right n) m
      have p' := p.add sa sb sc (outside a la na) (outside b lb nb) (outside c lc nc) tri
      apply hn _ _ p'
      exact insert_subset (mem_union_right _ la) (insert_subset (mem_union_right _ lb)
        (insert_subset (mem_union_right _ lc) (hr.trans (union_subset_union_right sub))))
    have prior := ih (Disjoint.mono_right sub dis) hn'
    have pair := two_columns G hp hn hus dis sub hi A ht
    have ab := distinct G tri.1
    have ac := distinct G tri.2.1
    have bc := distinct G tri.2.2.1
    have u (v : V) : (U.filter fun x => v ∈ A x).card ≤ U.card := card_filter_le _ _
    have av := u a
    have bv := u b
    have cv := u c
    have ax := pair a b sa sb la lb na nb ab
    have ay := pair a c sa sc la lc na nc ac
    have bx := pair b c sb sc lb lc nb nc bc
    have by' := pair b a sb sa lb la nb na ab.symm
    have cx := pair c a sc sa lc la nc na ac.symm
    have cy := pair c b sc sb lc lb nc nb bc.symm
    rw [sum_insert (by simp [ab,ac,na]),sum_insert (by simp [bc,nb]),sum_insert nc,Nat.succ_mul]
    omega

/-- A column with more than r+2 leaves makes each of its two companions
independent. This bound only requires pairwise compatibility within columns. -/
theorem columns (hp : Packing G S k H) (hn : ¬ Has G S (k+1))
    (hus : U ⊆ S) (dis : Disjoint U H) (hi : ∀ I ⊆ U, Indep G I → I.card ≤ r)
    (A : V → Finset V)
    (ht : ∀ x ∈ U, ∀ y ∈ U, G.adj x y → ∀ a ∈ A x, a ∈ A y → Tri G x y a) :
    (∑ x ∈ U, (A x ∩ H).card) ≤ k * (U.card + 2*(r+2)) := by
  rw [transpose_hits]
  exact column_sum G hp hus dis hi A ht (fun _ _ h => hn ⟨_,h⟩) _ (by omega) (.inl le_rfl)

/-- If the uncovered set has at least r+6 members, the case of three
columns of size at most r+2 also fits the large-column budget. -/
theorem columns_strong (hp : Packing G S k H) (hn : ¬ Has G S (k+1))
    (hus : U ⊆ S) (dis : Disjoint U H) (hi : ∀ I ⊆ U, Indep G I → I.card ≤ r)
    (hsize : r+6 ≤ U.card) (A : V → Finset V)
    (ht : ∀ x ∈ U, ∀ y ∈ U, G.adj x y → ∀ a ∈ A x, a ∈ A y → Tri G x y a) :
    (∑ x ∈ U, (A x ∩ H).card) ≤ k * (U.card + 2*r) := by
  rw [transpose_hits]
  exact column_sum G hp hus dis hi A ht (fun _ _ h => hn ⟨_,h⟩) _ le_rfl (.inr (by omega))

theorem columns_max (hp : Packing G S k H) (hn : ¬ Has G S (k+1))
    (hus : U ⊆ S) (dis : Disjoint U H) (hi : ∀ I ⊆ U, Indep G I → I.card ≤ r)
    (A : V → Finset V)
    (ht : ∀ x ∈ U, ∀ y ∈ U, G.adj x y → ∀ a ∈ A x, a ∈ A y → Tri G x y a) :
    (∑ x ∈ U, (A x ∩ H).card) ≤ k * max (U.card + 2*r) (3*(r+2)) := by
  rw [transpose_hits]
  exact column_sum G hp hus dis hi A ht (fun _ _ h => hn ⟨_,h⟩) _
    (le_max_left _ _) (.inr (le_max_right _ _))

end Pack

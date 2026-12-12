import Pack.Packing

namespace Pack

/-- Order where the two pieces meet, indexed by the size k of the
forbidden packing minus one. -/
noncomputable def turn (k : ℕ) : ℕ := 5*k+3

/-- Twice the extremal score bound. Below the cutoff the slope is one. -/
noncomputable def tent (k n : ℕ) : ℤ :=
  2*(n:ℤ)-2+(k:ℤ)*(2*(max n (turn k) : ℕ)-(k:ℤ)-3)

theorem tent_zero (n : ℕ) : tent 0 n = 2*(n:ℤ)-2 := by simp [tent]

theorem tent_empty (k : ℕ) (hk : 1 ≤ k) : 0 ≤ tent k 0 := by
  have h : 5*(k:ℤ)+3 ≤ (max 0 (turn k) : ℕ) := by unfold turn; omega
  have h' : 1 ≤ (k:ℤ) := by omega
  unfold tent
  rw [Nat.cast_zero]
  nlinarith only [h,h',mul_le_mul_of_nonneg_left h (Int.natCast_nonneg k)]

theorem tent_light (k n : ℕ) (h : 1 ≤ n) : tent k (n-1) + 2 ≤ tent k n := by
  have hh : ((max (n-1) (turn k) : ℕ) : ℤ) ≤ (max n (turn k) : ℕ) := by omega
  unfold tent
  rw [Nat.cast_sub h,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg k)]

theorem tent_drop (k n : ℕ) (hk : 1 ≤ k) (h : 1 ≤ n) :
    tent (k-1) (n-1) + 2*((n:ℤ)-1) ≤ tent k n := by
  have h₁ : 1 ≤ (k:ℤ) := by omega
  have h₂ : ((max (n-1) (turn (k-1)) : ℕ) : ℤ) + 1 ≤ (max n (turn k) : ℕ) := by
    unfold turn; omega
  have h₃ : (n:ℤ) ≤ (max n (turn k) : ℕ) := by omega
  unfold tent
  rw [Nat.cast_sub h,Nat.cast_sub hk,Nat.cast_one]
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₁)]

theorem tent_triple (k n : ℕ) (hk : 1 ≤ k) (h : 3 ≤ n) :
    tent (k-1) (n-3) + 2*((max n (turn k) : ℕ) + 2*(k:ℤ) - 1 +
      (if n+1 < turn k then 2*((k:ℤ)-1) else if n < turn k then (k:ℤ)-1 else 0)) ≤ tent k n := by
  have h₁ : 1 ≤ (k:ℤ) := by omega
  unfold tent
  rw [Nat.cast_sub h,Nat.cast_sub hk,Nat.cast_one,show ((3:ℕ):ℤ) = 3 from rfl]
  split
  · have h₂ : ((max (n-3) (turn (k-1)) : ℕ) : ℤ) + 5 ≤ (max n (turn k) : ℕ) := by
      unfold turn at *; omega
    linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₁)]
  · split
    · have h₂ : ((max (n-3) (turn (k-1)) : ℕ) : ℤ) + 4 ≤ (max n (turn k) : ℕ) := by
        unfold turn at *; omega
      linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₁)]
    have h₂ : ((max (n-3) (turn (k-1)) : ℕ) : ℤ) + 3 ≤ (max n (turn k) : ℕ) := by
      unfold turn; omega
    linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₁)]

theorem tent_large (k n : ℕ) (h : turn k ≤ n) :
    tent k n = 2*((k:ℤ)+1)*n - ((k:ℤ)+1)*(k+2) := by
  unfold tent
  rw [max_eq_left h]
  ring

end Pack

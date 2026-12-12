import Pack.Cost

namespace Pack

/-- Order where the two pieces meet, indexed by the size k of the
forbidden packing minus one. -/
noncomputable def cut (r k : ℕ) : ℕ := min (6*k+5) (5*k+r+4)

/-- Twice the extremal score bound. Below the cutoff the slope is one. -/
noncomputable def cap (r k n : ℕ) : ℤ :=
  2*(n:ℤ)-2+(k:ℤ)*(2*(max n (cut r k) : ℕ)-(k:ℤ)-3)

theorem cap_zero (r n : ℕ) : cap r 0 n = 2*(n:ℤ)-2 := by simp [cap]

theorem cap_empty (r k : ℕ) (hk : 1 ≤ k) : 0 ≤ cap r k 0 := by
  have h : 5*(k:ℤ)+4 ≤ (max 0 (cut r k) : ℕ) := by unfold cut; omega
  have h' : 1 ≤ (k:ℤ) := by omega
  unfold cap
  rw [Nat.cast_zero]
  nlinarith only [h,h',mul_le_mul_of_nonneg_left h (Int.natCast_nonneg k)]

theorem cap_light (r k n : ℕ) (h : 1 ≤ n) : cap r k (n-1) + 2 ≤ cap r k n := by
  have hh : ((max (n-1) (cut r k) : ℕ) : ℤ) ≤ (max n (cut r k) : ℕ) := by omega
  unfold cap
  rw [Nat.cast_sub h,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left hh (Int.natCast_nonneg k)]

theorem cap_drop (r k n : ℕ) (hk : 1 ≤ k) (h : 1 ≤ n) :
    cap r (k-1) (n-1) + 2*((n:ℤ)-1) ≤ cap r k n := by
  have h₁ : 1 ≤ (k:ℤ) := by omega
  have h₂ : ((max (n-1) (cut r (k-1)) : ℕ) : ℤ) + 1 ≤ (max n (cut r k) : ℕ) := by
    unfold cut; omega
  have h₃ : (n:ℤ) ≤ (max n (cut r k) : ℕ) := by omega
  unfold cap
  rw [Nat.cast_sub h,Nat.cast_sub hk,Nat.cast_one]
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₁)]

theorem cap_triple (r k n : ℕ) (hk : 1 ≤ k) (h : 3 ≤ n) :
    cap r (k-1) (n-3) + 2*((max n (cut r k) : ℕ) + 2*(k:ℤ) - 1 +
      (if n+1 < cut r k then 2*((k:ℤ)-1) else 0)) ≤ cap r k n := by
  have h₁ : 1 ≤ (k:ℤ) := by omega
  unfold cap
  rw [Nat.cast_sub h,Nat.cast_sub hk,Nat.cast_one,show ((3:ℕ):ℤ) = 3 from rfl]
  split
  · have h₂ : ((max (n-3) (cut r (k-1)) : ℕ) : ℤ) + 5 ≤ (max n (cut r k) : ℕ) := by
      unfold cut at *; omega
    linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₁)]
  · have h₂ : ((max (n-3) (cut r (k-1)) : ℕ) : ℤ) + 3 ≤ (max n (cut r k) : ℕ) := by
      unfold cut; omega
    linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h₁)]

theorem cap_large (r k n : ℕ) (h : cut r k ≤ n) :
    cap r k n = 2*((k:ℤ)+1)*n - ((k:ℤ)+1)*(k+2) := by
  unfold cap
  rw [max_eq_left h]
  ring

theorem pay_pivot {t : ℤ} {r k n : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (low : 2 ≤ t)
    (co : t ≤ 3*k+1)
    (hd : cut r k ≤ n+1 → t ≤ 2*k+2 ∧ (2 ≤ k → r ≤ k+1 → t ≤ k+(r:ℤ))) :
    t + (if (r:ℤ) < t then 1 else 2) + 2 * rowLimit k r t ≤
    (cut r k : ℤ) + 2*(k:ℤ) - 1 + (if n+1 < cut r k then 2*((k:ℤ)-1) else 0) := by
  unfold rowLimit cut at *
  by_cases h : min (6*k+5) (5*k+r+4) ≤ n+1
  · obtain ⟨u,v⟩ := hd h
    by_cases b : 2 ≤ k ∧ r ≤ k+1
    · have := v b.1 b.2
      split_ifs <;> omega
    split_ifs <;> omega
  split_ifs <;> omega

end Pack

import Mathlib.Tactic

namespace PrimePowerCaps

theorem succ_le_two_pow (a : ℕ) : a+1 ≤ 2^a := by
  induction a with
  | zero => norm_num
  | succ a ih => rw [pow_succ]; omega

theorem large_base (q p a : ℕ) (hp : 2^q ≤ p) : (a+1)^q ≤ p^a := by
  calc
    (a+1)^q ≤ (2^a)^q := Nat.pow_le_pow_left (succ_le_two_pow a) q
    _ = (2^q)^a := by rw [← pow_mul, ← pow_mul, Nat.mul_comm a q]
    _ ≤ p^a := Nat.pow_le_pow_left hp a

/-- Removing one unit of exponent of a large prime gives the extra 16/p factor. -/
theorem large_base_four_with_prime (p a : ℕ) (hp : 16 ≤ p) (ha : 1 ≤ a) :
    p*(a+1)^4 ≤ 16*p^a := by
  rcases a with _ | a
  · omega
  · have h : (a+1+1)^4 ≤ 16^(a+1) := by
      exact large_base 4 16 (a+1) (by norm_num)
    calc
      p*(a+1+1)^4 ≤ p*16^(a+1) := Nat.mul_le_mul_left p h
      _ = 16*p*16^a := by rw [pow_succ]; ring
      _ ≤ 16*p*p^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp a)
      _ = 16*p^(a+1) := by rw [pow_succ]; ring

theorem step_four (a : ℕ) (ha : 5 ≤ a) : (a+2)^4 ≤ 2*(a+1)^4 := by
  have h : 6*(a+2) ≤ 7*(a+1) := by omega
  have hh := Nat.pow_le_pow_left h 4
  rw [mul_pow, mul_pow] at hh
  norm_num at hh
  omega

theorem step_five (a : ℕ) (ha : 8 ≤ a) : (a+2)^5 ≤ 2*(a+1)^5 := by
  have h : 9*(a+2) ≤ 10*(a+1) := by omega
  have hh := Nat.pow_le_pow_left h 5
  rw [mul_pow, mul_pow] at hh
  norm_num at hh
  omega

theorem cap_four (p c d : ℕ) (hp : 2 ≤ p)
    (small : ∀ a ≤ 5, d*(a+1)^4 ≤ c*p^a) :
    ∀ a : ℕ, d*(a+1)^4 ≤ c*p^a := by
  intro a
  induction a with
  | zero => exact small 0 (by omega)
  | succ a ih =>
    by_cases ha : a+1 ≤ 5
    · exact small (a+1) ha
    · have h := step_four a (by omega)
      calc
        d*(a+1+1)^4 ≤ d*(2*(a+1)^4) := Nat.mul_le_mul_left d h
        _ = 2*(d*(a+1)^4) := by ring
        _ ≤ 2*(c*p^a) := Nat.mul_le_mul_left 2 ih
        _ ≤ p*(c*p^a) := Nat.mul_le_mul_right _ hp
        _ = c*p^(a+1) := by rw [pow_succ]; ring

theorem cap_five (p c d : ℕ) (hp : 2 ≤ p)
    (small : ∀ a ≤ 8, d*(a+1)^5 ≤ c*p^a) :
    ∀ a : ℕ, d*(a+1)^5 ≤ c*p^a := by
  intro a
  induction a with
  | zero => exact small 0 (by omega)
  | succ a ih =>
    by_cases ha : a+1 ≤ 8
    · exact small (a+1) ha
    · have h := step_five a (by omega)
      calc
        d*(a+1+1)^5 ≤ d*(2*(a+1)^5) := Nat.mul_le_mul_left d h
        _ = 2*(d*(a+1)^5) := by ring
        _ ≤ 2*(c*p^a) := Nat.mul_le_mul_left 2 ih
        _ ≤ p*(c*p^a) := Nat.mul_le_mul_right _ hp
        _ = c*p^(a+1) := by rw [pow_succ]; ring

theorem four_2 : ∀ a : ℕ, 32*(a+1)^4 ≤ 1296*2^a := by
  apply cap_four 2 1296 32 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem four_3 : ∀ a : ℕ, 27*(a+1)^4 ≤ 256*3^a := by
  apply cap_four 3 256 27 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem four_5 : ∀ a : ℕ, 25*(a+1)^4 ≤ 81*5^a := by
  apply cap_four 5 81 25 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem four_7 : ∀ a : ℕ, 7*(a+1)^4 ≤ 16*7^a := by
  apply cap_four 7 16 7 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem four_11 : ∀ a : ℕ, 11*(a+1)^4 ≤ 16*11^a := by
  apply cap_four 11 16 11 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem four_13 : ∀ a : ℕ, 13*(a+1)^4 ≤ 16*13^a := by
  apply cap_four 13 16 13 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem five_2 : ∀ a : ℕ, 64*(a+1)^5 ≤ 16807*2^a := by
  apply cap_five 2 16807 64 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem five_3 : ∀ a : ℕ, 81*(a+1)^5 ≤ 3125*3^a := by
  apply cap_five 3 3125 81 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem five_5 : ∀ a : ℕ, 25*(a+1)^5 ≤ 243*5^a := by
  apply cap_five 5 243 25 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem five_7 : ∀ a : ℕ, 49*(a+1)^5 ≤ 243*7^a := by
  apply cap_five 7 243 49 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem five_11 : ∀ a : ℕ, 11*(a+1)^5 ≤ 32*11^a := by
  apply cap_five 11 32 11 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem five_13 : ∀ a : ℕ, 13*(a+1)^5 ≤ 32*13^a := by
  apply cap_five 13 32 13 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem five_17 : ∀ a : ℕ, 17*(a+1)^5 ≤ 32*17^a := by
  apply cap_five 17 32 17 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem five_19 : ∀ a : ℕ, 19*(a+1)^5 ≤ 32*19^a := by
  apply cap_five 19 32 19 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem five_23 : ∀ a : ℕ, 23*(a+1)^5 ≤ 32*23^a := by
  apply cap_five 23 32 23 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem five_29 : ∀ a : ℕ, 29*(a+1)^5 ≤ 32*29^a := by
  apply cap_five 29 32 29 (by decide)
  intro a ha; interval_cases a <;> norm_num

theorem five_31 : ∀ a : ℕ, 31*(a+1)^5 ≤ 32*31^a := by
  apply cap_five 31 32 31 (by decide)
  intro a ha; interval_cases a <;> norm_num

end PrimePowerCaps

import Mathlib.Tactic

namespace ArithmeticBounds

def tri (k : ℕ) : ℕ := k * (k + 1) / 2
def H (t : ℕ) : ℕ := tri ((t + 1) / 2) ^ 2
def B (t : ℕ) : ℕ := 3 * H t + 2

theorem two_tri (k : ℕ) : 2 * tri k = k * (k + 1) := by
  unfold tri
  have h : k * (k + 1) % 2 = 0 := by
    rw [Nat.mul_mod]
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h
    · simp [h]
    · have h' : (k + 1) % 2 = 0 := by omega
      simp [h, h']
  omega

theorem tri_mono : Monotone tri := by
  intro a b hab
  have hmul : a * (a + 1) ≤ b * (b + 1) :=
    Nat.mul_le_mul hab (by omega)
  unfold tri
  omega

theorem H_mono : Monotone H := by
  intro a b hab
  unfold H
  have h : tri ((a + 1) / 2) ≤ tri ((b + 1) / 2) :=
    tri_mono (by omega)
  exact Nat.pow_le_pow_left h 2

theorem B_mono : Monotone B := by
  intro a b hab
  unfold B
  have h := H_mono hab
  omega

theorem H_double (t : ℕ) : H (2 * t) ≤ 16 * H t := by
  let k := (t + 1) / 2
  have hk : t ≤ 2 * k := by dsimp [k]; omega
  have hdouble : (2 * t + 1) / 2 = t := by omega
  have hT : tri t ≤ 4 * tri k := by
    have hmul : t * (t + 1) ≤ (2 * k) * (2 * k + 1) :=
      Nat.mul_le_mul hk (by omega)
    have ht := two_tri t
    have hk' := two_tri k
    nlinarith
  unfold H
  rw [hdouble]
  change tri t ^ 2 ≤ 16 * tri k ^ 2
  have hsq := Nat.mul_le_mul hT hT
  nlinarith

theorem B_double (t : ℕ) : B (2 * t) ≤ 16 * B t := by
  have h := H_double t
  unfold B
  omega

theorem B_large (t : ℕ) (ht : 30 ≤ t) : 16 * B t ≤ t ^ 4 := by
  let k := (t+1)/2
  let f := tri k
  have hk : 2*k ≤ t+1 := by dsimp [k]; omega
  have hk' : 2*(k+1) ≤ t+3 := by omega
  have hmul := Nat.mul_le_mul hk hk'
  have htri := two_tri k
  change 2 * f = k*(k+1) at htri
  have hf : 8*f ≤ (t+1)*(t+3) := by nlinarith
  have h1 : 30*(t+1) ≤ 31*t := by omega
  have h2 : 30*(t+3) ≤ 33*t := by omega
  have h12 := Nat.mul_le_mul h1 h2
  have hscaled : 7200*f ≤ 1023*t^2 := by nlinarith
  have hsq := Nat.mul_le_mul hscaled hscaled
  have hsq' : 51840000 * f^2 ≤ 1046529*t^4 := by nlinarith
  have ht4 : 810000 ≤ t^4 := by
    have h := Nat.pow_le_pow_left ht 4
    norm_num at h
    exact h
  unfold B H
  change 16 * (3*f^2 + 2) ≤ t^4
  omega

theorem finite_bound (m t : ℕ) (hm : m ≤ B t)
    (h5 : t^5 ≤ 17600000*m) : m < 10^23 := by
  by_cases ht : 30 ≤ t
  · by_cases hz : m = 0
    · simp [hz]
    · have hmt : 16*m ≤ t^4 := by
        have h := B_large t ht
        omega
      have hcancel : (16*t)*m ≤ 17600000*m := by
        calc
          (16*t)*m = (16*m)*t := by ring
          _ ≤ t^4*t := Nat.mul_le_mul_right t hmt
          _ = t^5 := by ring
          _ ≤ 17600000*m := h5
      have htb : 16*t ≤ 17600000 := Nat.le_of_mul_le_mul_right hcancel (Nat.pos_of_ne_zero hz)
      have htlim : t ≤ 1100000 := by omega
      have hpow := Nat.pow_le_pow_left htlim 4
      norm_num at hpow
      norm_num
      omega
  · have ht' : t ≤ 29 := by omega
    have h := B_mono ht'
    have h' : B 29 = 43202 := by native_decide
    rw [h'] at h
    norm_num
    omega

theorem B_half (t : ℕ) (ht : 2 ≤ t) : 2 * B t ≤ t^4 := by
  by_cases h : 30 ≤ t
  · have hh := B_large t h
    omega
  · interval_cases t <;> norm_num [B, H, tri]

/-- Prime cutoff from the rational, small-prime ratio bound. -/
theorem prime_cutoff (m t p : ℕ) (hm : m ≤ B t) (hp : p ≤ m)
    (hr : p * t^4 ≤ 81456*m) : p < 60000 := by
  by_cases ht : 2 ≤ t
  · have h := B_half t ht
    have hm2 : 2*m ≤ t^4 := by omega
    have hc : (2*p)*t^4 ≤ 81456*t^4 := calc
      (2*p)*t^4 = 2*(p*t^4) := by ring
      _ ≤ 2*(81456*m) := Nat.mul_le_mul_left 2 hr
      _ = 81456*(2*m) := by ring
      _ ≤ 81456*t^4 := Nat.mul_le_mul_left 81456 hm2
    have htpos : 0 < t^4 := pow_pos (by omega) _
    have hpb : 2*p ≤ 81456 := Nat.le_of_mul_le_mul_right hc htpos
    omega
  · have ht' : t ≤ 1 := by omega
    have h := B_mono ht'
    have h' : B 1 = 5 := by decide
    rw [h'] at h
    omega

end ArithmeticBounds

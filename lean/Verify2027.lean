import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace Verify2027

/-- Number of positive divisors, for positive n. -/
def tau (n : ℕ) : ℕ := n.divisors.card

def tri (k : ℕ) : ℕ := k * (k + 1) / 2

def H (t : ℕ) : ℕ := (tri ((t+1)/2))^2

def Sol (n : ℕ) : Prop := 0 < n ∧ H (tau n) + H (tau (n+1)) + H (tau (n+2)) = n

lemma tau_pos {n : ℕ} (hn : 0 < n) : 0 < tau n := by
  unfold tau
  apply Finset.card_pos.mpr
  exact ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩⟩

lemma H_mono : Monotone H := by
  intro a b hab
  unfold H tri
  gcongr

lemma H_pos {t : ℕ} (ht : 0 < t) : 0 < H t := by
  have h : H 1 ≤ H t := H_mono (by omega)
  exact lt_of_lt_of_le (show 0 < H 1 by decide) h

lemma sol_2027 : Sol 2027 := by unfold Sol; native_decide

/-- Select an argument whose divisor count is maximal. -/
lemma exists_max_arg {n : ℕ} (hn : Sol n) : ∃ m : ℕ,
    n ≤ m ∧ m ≤ n+2 ∧ H (tau m) + 2 ≤ n ∧ n ≤ 3*H (tau m) := by
  have he := hn.2
  have hn0 := hn.1
  have hp0 := H_pos (tau_pos hn.1)
  have hp1 := H_pos (tau_pos (n := n+1) (by omega))
  have hp2 := H_pos (tau_pos (n := n+2) (by omega))
  by_cases h01 : tau n ≤ tau (n+1)
  · by_cases h12 : tau (n+1) ≤ tau (n+2)
    · have h0 := H_mono (le_trans h01 h12)
      have h1 := H_mono h12
      exact ⟨n+2, by omega, by omega, by omega, by omega⟩
    · have h0 := H_mono h01
      have h2 := H_mono (Nat.le_of_lt (Nat.lt_of_not_ge h12))
      exact ⟨n+1, by omega, by omega, by omega, by omega⟩
  · by_cases h02 : tau n ≤ tau (n+2)
    · have h1 := H_mono (le_trans (Nat.le_of_lt (Nat.lt_of_not_ge h01)) h02)
      have h0 := H_mono h02
      exact ⟨n+2, by omega, by omega, by omega, by omega⟩
    · have h1 := H_mono (Nat.le_of_lt (Nat.lt_of_not_ge h01))
      have h2 := H_mono (Nat.le_of_lt (Nat.lt_of_not_ge h02))
      exact ⟨n, by omega, by omega, by omega, by omega⟩

/-- Exact parity identity, without assumptions on the quotient. -/
lemma twice_tri (k : ℕ) : 2 * tri k = k * (k+1) := by
  unfold tri
  have hd : k*k+k = k*(k+1) := by ring
  have hEven : 2 ∣ k*(k+1) := by
    by_cases hk : 2 ∣ k
    · exact dvd_mul_of_dvd_left hk _
    · have h2 : 2 ∣ k+1 := by omega
      exact dvd_mul_of_dvd_right h2 _
  exact Nat.mul_div_cancel' hEven

lemma tri_shift (k a : ℕ) : tri (k+2*a) = tri k + a*(2*k+2*a+1) := by
  have h₁ := twice_tri (k+2*a)
  have h₂ := twice_tri k
  nlinarith

lemma tri_mod9 (k : ℕ) : tri k ^ 2 % 9 = 0 ∨ tri k ^ 2 % 9 = 1 := by
  let r := k % 18
  let q := k / 18
  have hk : k = r + 2*(9*q) := by dsimp [r,q]; omega
  rw [hk, tri_shift]
  have hm : (tri r + 9*q*(2*r+2*(9*q)+1))^2 % 9 = tri r ^ 2 % 9 := by
    have he : 9*q*(2*r+2*(9*q)+1) = 9*(q*(2*r+2*(9*q)+1)) := by ring
    rw [he]
    simp [Nat.add_mod, Nat.pow_mod]
  rw [hm]
  have hr : r < 18 := Nat.mod_lt _ (by decide)
  interval_cases r <;> decide

lemma tri_mod7 (k : ℕ) : tri k ^ 2 % 7 = 0 ∨ tri k ^ 2 % 7 = 1 ∨ tri k ^ 2 % 7 = 2 := by
  let r := k % 14
  let q := k / 14
  have hk : k = r + 2*(7*q) := by dsimp [r,q]; omega
  rw [hk, tri_shift]
  have hm : (tri r + 7*q*(2*r+2*(7*q)+1))^2 % 7 = tri r ^ 2 % 7 := by
    have he : 7*q*(2*r+2*(7*q)+1) = 7*(q*(2*r+2*(7*q)+1)) := by ring
    rw [he]
    simp [Nat.add_mod, Nat.pow_mod]
  rw [hm]
  have hr : r < 14 := Nat.mod_lt _ (by decide)
  interval_cases r <;> decide

lemma sol_mod9 {n : ℕ} (hn : Sol n) : n % 9 ≤ 3 := by
  have h0 := tri_mod9 ((tau n+1)/2)
  have h1 := tri_mod9 ((tau (n+1)+1)/2)
  have h2 := tri_mod9 ((tau (n+2)+1)/2)
  have he := hn.2
  unfold H at he
  omega

lemma seven_dvd_sq {a : ℕ} (ha : a^2 % 7 = 0) : 7 ∣ a := by
  have hd : 7 ∣ a^2 := Nat.dvd_of_mod_eq_zero ha
  exact (show Nat.Prime 7 by decide).dvd_of_dvd_pow hd

lemma sol_seven {n : ℕ} (hn : Sol n) (h7 : 7 ∣ n) : 49 ∣ n := by
  let a := tri ((tau n+1)/2)
  let b := tri ((tau (n+1)+1)/2)
  let c := tri ((tau (n+2)+1)/2)
  have he : a^2+b^2+c^2=n := hn.2
  have h0 := tri_mod7 ((tau n+1)/2)
  have h1 := tri_mod7 ((tau (n+1)+1)/2)
  have h2 := tri_mod7 ((tau (n+2)+1)/2)
  change a^2%7=0 ∨ a^2%7=1 ∨ a^2%7=2 at h0
  change b^2%7=0 ∨ b^2%7=1 ∨ b^2%7=2 at h1
  change c^2%7=0 ∨ c^2%7=1 ∨ c^2%7=2 at h2
  have ha : a^2 % 7 = 0 := by omega
  have hb : b^2 % 7 = 0 := by omega
  have hc : c^2 % 7 = 0 := by omega
  obtain ⟨x,hx⟩ := seven_dvd_sq ha
  obtain ⟨y,hy⟩ := seven_dvd_sq hb
  obtain ⟨z,hz⟩ := seven_dvd_sq hc
  rw [← he, hx, hy, hz]
  exact ⟨x^2+y^2+z^2, by ring⟩

end Verify2027

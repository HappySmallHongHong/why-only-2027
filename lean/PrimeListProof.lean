import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic
import Search2027Core

namespace PrimeListProof
open Search2027Core

theorem primeTest_correct (p : ℕ) : primeTest p = true ↔ Nat.Prime p := by
  simp [primeTest]

theorem primes_pairwise : primes.Pairwise (· < ·) := by
  unfold primes
  exact List.Pairwise.filter _ List.pairwise_lt_range

theorem list_takeWhile_cover (q p : ℕ) (l : List ℕ)
    (hpair : l.Pairwise (·<·)) (hp : p∈l) (h : p<q) :
    p ∈ l.takeWhile (· < q) := by
  induction l with
  | nil => simp at hp
  | cons a l ih =>
    have hh := List.pairwise_cons.mp hpair
    rcases List.mem_cons.mp hp with hpa | hpl
    · subst a
      simp [List.takeWhile, h]
    · have ha : a < q := lt_trans (hh.1 p hpl) h
      simp [List.takeWhile, ha, ih hh.2 hpl]

theorem smallPrimes_prime (q : ℕ) : ∀ p∈smallPrimes q, Nat.Prime p := by
  intro p hp
  unfold smallPrimes at hp
  have hp' : p∈primes := (List.takeWhile_sublist (· < q)).subset hp
  unfold primes at hp'
  exact (primeTest_correct p).1 (List.mem_filter.mp hp').2

theorem smallPrimes_cover (q : ℕ) (hq : q ≤ 60000) :
    ∀ p, Nat.Prime p → p<q → p ∈ smallPrimes q := by
  intro p hp hpq
  apply list_takeWhile_cover q p primes primes_pairwise _ hpq
  unfold primes
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (by omega), (primeTest_correct p).2 hp⟩

theorem primes_prime {p : ℕ} (hp : p∈primes) : Nat.Prime p := by
  unfold primes at hp
  exact (primeTest_correct p).1 (List.mem_filter.mp hp).2

theorem primes_contains (p : ℕ) (hp : Nat.Prime p) (hb : p<60000) : p∈primes := by
  unfold primes
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), (primeTest_correct p).2 hp⟩

end PrimeListProof

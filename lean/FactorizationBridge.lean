import Coverage2027
import PrimeListProof
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Factorization.Basic

namespace FactorizationBridge
open Search2027Core Coverage2027 PrimeListProof

theorem factorization_value (m : ℕ) (hm : m≠0) (ps : List ℕ) (hnd : ps.Nodup)
    (hcover : ∀ p∈m.primeFactors, p∈ps) : value ps m.factorization = m := by
  unfold value
  rw [← List.prod_toFinset _ hnd]
  have hh : m.primeFactors ⊆ ps.toFinset := fun p hp => List.mem_toFinset.mpr (hcover p hp)
  calc
    (∏ p ∈ ps.toFinset, p ^ m.factorization p) =
      ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        symm
        apply Finset.prod_subset hh
        intro p _ hp
        have hz : m.factorization p = 0 := by
          apply Finsupp.not_mem_support_iff.mp
          simpa only [Nat.support_factorization] using hp
        simp [hz]
    _ = m := by rw [← Nat.prod_factorization_eq_prod_primeFactors]; exact Nat.factorization_prod_pow_eq_self hm

theorem factorization_count (m : ℕ) (hm : m≠0) (ps : List ℕ) (hnd : ps.Nodup)
    (hcover : ∀ p∈m.primeFactors, p∈ps) : count ps m.factorization = m.divisors.card := by
  unfold count
  rw [← List.prod_toFinset _ hnd, Nat.card_divisors hm]
  have hh : m.primeFactors ⊆ ps.toFinset := fun p hp => List.mem_toFinset.mpr (hcover p hp)
  symm
  apply Finset.prod_subset hh
  intro p _ hp
  have hz : m.factorization p = 0 := by
    apply Finsupp.not_mem_support_iff.mp
    simpa only [Nat.support_factorization] using hp
  simp [hz]

theorem test_of_result (m : ℕ) (hm : 0<m) (hN : m≤N) (hB : m≤B m.divisors.card)
    (hcover : ∀ p∈m.primeFactors, p∈primes) (hresult : result = true) :
    test m m.divisors.card = true := by
  have hv := factorization_value m (by omega) primes primes_pairwise.nodup hcover
  have ht := factorization_count m (by omega) primes primes_pairwise.nodup hcover
  have hs : primes.Pairwise (·≤·) := primes_pairwise.imp (fun h => Nat.le_of_lt h)
  have hp : ∀ p∈primes, 2≤p := fun p h => (primes_prime h).two_le
  have hscan : scan 1 1 primes = true := hresult
  have hf := scan_complete primes m.factorization 1 1 hp hs (by decide)
    (by simpa only [one_mul, hv] using hN)
    (by simpa only [one_mul,hv,ht] using hB) hscan
  simpa only [one_mul,hv,ht] using hf

end FactorizationBridge

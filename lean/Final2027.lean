import Verify2027
import FactorBounds
import FactorPrimeBound
import FactorizationBridge
import TestSound

namespace Final2027

/-- All mathematical implications, including the reduction to a finite exhaustive search,
    verified independently of the native certificate evaluation. -/
theorem uniqueness_of_result (hresult : Search2027Core.result = true) (n : ℕ) : Verify2027.Sol n ↔ n = 2027 := by
  constructor
  · intro hn
    obtain ⟨m, hm1, hm2, hmlo, hmhi⟩ := Verify2027.exists_max_arg hn
    have hm : 0<m := lt_of_lt_of_le hn.1 hm1
    have hB : m ≤ Search2027Core.B m.divisors.card := by
      have hnhi : n ≤ 3*Search2027Core.H m.divisors.card := hmhi
      unfold Search2027Core.B
      omega
    have h5 := FactorBounds.tau5_bound m hm.ne'
    have hN : m < Search2027Core.N := ArithmeticBounds.finite_bound m m.divisors.card hB h5
    have hcover : ∀ p∈m.primeFactors, p∈Search2027Core.primes := by
      intro p hp
      have hpprime := Nat.prime_of_mem_primeFactors hp
      have hplim : p < 60000 := by
        by_cases hp17 : 17≤p
        · have hratio := FactorPrimeBoundAux.prime_factor_ratio m p hm.ne' hp hp17
          have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
          exact ArithmeticBounds.prime_cutoff m m.divisors.card p hB (Nat.le_of_dvd hm hpdvd) hratio
        · omega
      exact PrimeListProof.primes_contains p hpprime hplim
    have ht := FactorizationBridge.test_of_result m hm hN.le hB hcover hresult
    exact TestSound.test_sound n m hn.1 hm1 hm2 hn.2 hmlo hB ht
  · rintro rfl
    exact Verify2027.sol_2027

end Final2027

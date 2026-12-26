import PrimeListProof
import NeighborBounds

namespace TestSound
open Search2027Core
open PrimeListProof NeighborBounds

theorem testPair_sound (m t i n : ℕ) (hmi : m-i=n) (hn : 0<n)
    (hlo : H t+2 ≤ n)
    (heq : H (n+(i+1)%3).divisors.card + H (n+(i+2)%3).divisors.card = n-H t)
    (htest : testPair m t i = true) : n=2027 := by
  by_contra hne
  unfold testPair at htest
  dsimp only at htest
  rw [hmi, if_neg (by omega : ¬ (n=0 ∨ n=2027 ∨ n<H t+2))] at htest
  let x := n+(i+1)%3
  let y := n+(i+2)%3
  have hx : 0<x := by dsimp [x]; omega
  have hy : 0<y := by dsimp [y]; omega
  have ux := U_sound 37 x hx (by decide) (smallPrimes_prime 37) (smallPrimes_cover 37 (by decide))
  have uy := U_sound 37 y hy (by decide) (smallPrimes_prime 37) (smallPrimes_cover 37 (by decide))
  change H x.divisors.card + H y.divisors.card = n-H t at heq
  change (if U 37 x + U 37 y < n-H t then true else
      !(W 211 x).any (fun a => (W 211 y).any (fun b => a+b == n-H t))) = true at htest
  rw [if_neg (by omega : ¬ (U 37 x+U 37 y < n-H t))] at htest
  have wx := W_sound 211 x hx (by decide) (smallPrimes_prime 211) (smallPrimes_cover 211 (by decide))
  have wy := W_sound 211 y hy (by decide) (smallPrimes_prime 211) (smallPrimes_cover 211 (by decide))
  have hw : (W 211 x).any (fun a => (W 211 y).any (fun b => a+b == n-H t)) = true := by
    apply List.any_eq_true.mpr
    refine ⟨H x.divisors.card, wx, List.any_eq_true.mpr ?_⟩
    exact ⟨H y.divisors.card, wy, by rw [heq]; simp⟩
  simp [hw] at htest

theorem test_sound (n m : ℕ) (hn : 0<n) (hm1 : n≤m) (hm2 : m≤n+2)
    (heq : H n.divisors.card + H (n+1).divisors.card + H (n+2).divisors.card = n)
    (hmlo : H m.divisors.card+2 ≤ n) (hmhi : m ≤ B m.divisors.card)
    (htest : test m m.divisors.card = true) : n=2027 := by
  unfold test at htest
  rw [if_neg (by omega : ¬ (m>B m.divisors.card ∨ m<H m.divisors.card+2))] at htest
  simp only [Bool.and_eq_true] at htest
  rcases (show m=n ∨ m=n+1 ∨ m=n+2 by omega) with h | h | h
  · subst m
    apply testPair_sound n n.divisors.card 0 n (by omega) hn hmlo _ htest.1.1
    norm_num
    omega
  · subst m
    apply testPair_sound (n+1) (n+1).divisors.card 1 n (by omega) hn hmlo _ htest.1.2
    norm_num
    omega
  · subst m
    apply testPair_sound (n+2) (n+2).divisors.card 2 n (by omega) hn hmlo _ htest.2
    norm_num
    omega

end TestSound

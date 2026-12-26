import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
import Search2027Core

namespace NeighborBounds
open Search2027Core

theorem succ_le_two_pow (a : ℕ) : a+1 ≤ 2^a := by
  induction a with
  | zero => norm_num
  | succ a ih => rw [pow_succ]; omega

theorem remainderPow_eq (q x : ℕ) (hq : 1 < q) :
    remainderPow q x = 2^(Nat.log q x) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : q ≤ x
    · rw [remainderPow, dif_pos ⟨hq,hx⟩, Nat.log_of_one_lt_of_le hq hx]
      rw [ih (x/q) (Nat.div_lt_self (by omega) hq)]
      rw [pow_succ, Nat.mul_comm]
    · rw [remainderPow, dif_neg (by omega : ¬(1<q ∧ q≤x)), Nat.log_of_lt (by omega : x<q)]
      norm_num

theorem residual_tau_bound (q x : ℕ) (hq : 1 < q) (hx : 0 < x)
    (hlarge : ∀ p ∈ x.primeFactors, q ≤ p) :
    x.divisors.card ≤ remainderPow q x := by
  let e := ∑ p ∈ x.primeFactors, x.factorization p
  have hqpow : q^e ≤ x := by
    dsimp [e]
    rw [← Finset.prod_pow_eq_pow_sum]
    calc
      (∏ p ∈ x.primeFactors, q ^ x.factorization p) ≤
          ∏ p ∈ x.primeFactors, p ^ x.factorization p :=
        Finset.prod_le_prod' fun p hp =>
          Nat.pow_le_pow_left (hlarge p hp) _
      _ = x := by
        rw [← Nat.prod_factorization_eq_prod_primeFactors]
        exact Nat.factorization_prod_pow_eq_self (by omega)
  have htau : x.divisors.card ≤ 2^e := by
    rw [Nat.card_divisors (by omega : x ≠ 0)]
    dsimp [e]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' fun p _ => succ_le_two_pow (x.factorization p)
  rw [remainderPow_eq q x hq]
  exact htau.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_log_of_pow_le hq hqpow))

theorem strip_spec (p x : ℕ) (hp : Nat.Prime p) (hx : 0 < x) :
    0 < (strip p x).1 ∧ ¬ p ∣ (strip p x).1 ∧
      x = (strip p x).1 * p^(strip p x).2 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : 1<p ∧ 0<x ∧ x%p=0
    · have hlt : x/p < x := Nat.div_lt_self hx hp.one_lt
      have hdiv : p ∣ x := Nat.dvd_of_mod_eq_zero h.2.2
      have hpos : 0 < x/p := Nat.div_pos (Nat.le_of_dvd hx hdiv) hp.pos
      have hh := ih (x/p) hlt hpos
      rw [strip, dif_pos h]
      rcases hs : strip p (x/p) with ⟨r,e⟩
      rw [hs] at hh
      simp only [Prod.fst, Prod.snd] at hh ⊢
      refine ⟨hh.1, hh.2.1, ?_⟩
      calc
        x = (x/p)*p := (Nat.div_mul_cancel hdiv).symm
        _ = (r*p^e)*p := by rw [hh.2.2]
        _ = r*p^(e+1) := by rw [pow_succ]; ring
    · rw [strip, dif_neg h]
      simp only [Prod.fst, Prod.snd, pow_zero, mul_one, and_true]
      refine ⟨hx, ?_⟩
      intro hd
      exact h ⟨hp.one_lt, hx, Nat.mod_eq_zero_of_dvd hd⟩

theorem strip_tau (p x : ℕ) (hp : Nat.Prime p) (hx : 0 < x) :
    x.divisors.card = ((strip p x).2+1) * (strip p x).1.divisors.card := by
  have hs := strip_spec p x hp hx
  rcases he : strip p x with ⟨r,e⟩
  rw [he] at hs
  simp only [Prod.fst, Prod.snd] at hs ⊢
  have hcop : (p^e).Coprime r := ((hp.coprime_iff_not_dvd).2 hs.2.1).pow_left e
  have ht : (p^e).divisors.card = e+1 := by
    rw [Nat.divisors_prime_pow hp]
    simp
  calc
    x.divisors.card = (p^e*r).divisors.card := by
      rw [hs.2.2, Nat.mul_comm r]
    _ = (p^e).divisors.card * r.divisors.card := hcop.card_divisors_mul
    _ = (e+1)*r.divisors.card := by rw [ht]

theorem stripAll_spec (ps : List ℕ) (x d : ℕ) (hx : 0 < x)
    (hp : ∀ p ∈ ps, Nat.Prime p) :
    0 < (stripAll ps x d).1 ∧ (stripAll ps x d).1 ∣ x ∧
    (∀ p ∈ ps, ¬ p ∣ (stripAll ps x d).1) ∧
    (stripAll ps x d).2 * (stripAll ps x d).1.divisors.card = d*x.divisors.card := by
  induction ps generalizing x d with
  | nil => simp [stripAll, hx]
  | cons p ps ih =>
    have hprime : Nat.Prime p := hp p (by simp)
    have hs := strip_spec p x hprime hx
    have ht := strip_tau p x hprime hx
    rcases he : strip p x with ⟨r,e⟩
    rw [he] at hs ht
    simp only [Prod.fst, Prod.snd] at hs ht
    have hi := ih r (d*(e+1)) hs.1 (fun q hq => hp q (by simp [hq]))
    simp only [stripAll, he]
    refine ⟨hi.1, dvd_trans hi.2.1 ?_, ?_, ?_⟩
    · exact ⟨p^e, hs.2.2⟩
    · intro q hq
      rcases List.mem_cons.mp hq with hq | hq
      · subst q
        exact fun hdiv => hs.2.1 (dvd_trans hdiv hi.2.1)
      · exact hi.2.2.1 q hq
    · calc
        (stripAll ps r (d*(e+1))).2 *
             (stripAll ps r (d*(e+1))).1.divisors.card =
               (d*(e+1))*r.divisors.card := hi.2.2.2
        _ = d*x.divisors.card := by rw [ht]; ring

theorem H_mono : Monotone H := by
  intro a b hab
  unfold H tri
  gcongr

theorem W_lo_le (r : ℕ) (hr : 0 < r) : (if r == 1 then 1 else 2) ≤ r.divisors.card := by
  by_cases h : r = 1
  · subst r
    simp [Nat.divisors_one]
  · have ht : 1 < r.divisors.card :=
      Finset.one_lt_card.mpr ⟨r, Nat.mem_divisors_self r (by omega), 1,
        Nat.one_mem_divisors.mpr (by omega), h⟩
    simp [h, show 2 ≤ r.divisors.card by omega]

theorem stripAll_residual (q x : ℕ) (hx : 0<x) (hq : 1<q)
    (hprime : ∀ p ∈ smallPrimes q, Nat.Prime p)
    (hcover : ∀ p, Nat.Prime p → p<q → p ∈ smallPrimes q) :
    x.divisors.card = (stripAll (smallPrimes q) x 1).2 *
      (stripAll (smallPrimes q) x 1).1.divisors.card ∧
    (if (stripAll (smallPrimes q) x 1).1 == 1 then 1 else 2) ≤
      (stripAll (smallPrimes q) x 1).1.divisors.card ∧
    (stripAll (smallPrimes q) x 1).1.divisors.card ≤
      remainderPow q (stripAll (smallPrimes q) x 1).1 := by
  have hs := stripAll_spec (smallPrimes q) x 1 hx hprime
  rcases he : stripAll (smallPrimes q) x 1 with ⟨r,d⟩
  rw [he] at hs
  simp only [Prod.fst, Prod.snd, one_mul] at hs ⊢
  have hl : ∀ p ∈ r.primeFactors, q ≤ p := by
    intro p hp
    have hpp := Nat.mem_primeFactors.mp hp
    by_contra h
    exact hs.2.2.1 p (hcover p hpp.1 (by omega)) hpp.2.1
  exact ⟨hs.2.2.2.symm, W_lo_le r hs.1, residual_tau_bound q r hq hs.1 hl⟩

theorem U_sound (q x : ℕ) (hx : 0<x) (hq : 1<q)
    (hprime : ∀ p ∈ smallPrimes q, Nat.Prime p)
    (hcover : ∀ p, Nat.Prime p → p<q → p ∈ smallPrimes q) :
    H (x.divisors.card) ≤ U q x := by
  have hs := stripAll_residual q x hx hq hprime hcover
  rcases he : stripAll (smallPrimes q) x 1 with ⟨r,d⟩
  rw [he] at hs
  simp only [Prod.fst, Prod.snd] at hs
  unfold U
  rw [he, hs.1]
  exact H_mono (Nat.mul_le_mul_left d hs.2.2)

theorem W_sound (q x : ℕ) (hx : 0<x) (hq : 1<q)
    (hprime : ∀ p ∈ smallPrimes q, Nat.Prime p)
    (hcover : ∀ p, Nat.Prime p → p<q → p ∈ smallPrimes q) :
    H (x.divisors.card) ∈ W q x := by
  have hs := stripAll_residual q x hx hq hprime hcover
  rcases he : stripAll (smallPrimes q) x 1 with ⟨r,d⟩
  rw [he] at hs
  simp only [Prod.fst, Prod.snd] at hs
  unfold W
  rw [he]
  let lo := if r == 1 then 1 else 2
  let hi := remainderPow q r
  change H x.divisors.card ∈ (List.range (hi+1-lo)).map (fun j => H (d*(j+lo)))
  have hlo : lo ≤ r.divisors.card := hs.2.1
  have hhi : r.divisors.card ≤ hi := hs.2.2
  apply List.mem_map.mpr
  refine ⟨r.divisors.card-lo, List.mem_range.mpr (by omega), ?_⟩
  rw [show r.divisors.card-lo+lo = r.divisors.card by omega, ←hs.1]

end NeighborBounds

import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
import PrimePowerCaps

namespace FactorPrimeBoundAux

def cap4 : ℕ → ℚ
  | 2 => 81/2
  | 3 => 256/27
  | 5 => 81/25
  | 7 => 16/7
  | 11 => 16/11
  | 13 => 16/13
  | _ => 1

theorem cap4_one (p : ℕ) : 1 ≤ cap4 p := by
  unfold cap4
  split <;> norm_num

theorem cap4_large (p : ℕ) (hp : 17≤p) : cap4 p = 1 := by
  unfold cap4
  split <;> first | rfl | omega

theorem bound4 (p a : ℕ) (hp : p.Prime) :
    ((a:ℚ)+1)^4 ≤ cap4 p * (p:ℚ)^a := by
  by_cases hlarge : 17≤p
  · rw [cap4_large p hlarge, one_mul]
    exact_mod_cast (PrimePowerCaps.large_base 4 p a (by norm_num; omega))
  · have hlo := hp.two_le
    interval_cases p <;> norm_num [cap4] at hp ⊢
    · have h : (32:ℚ)*((a:ℚ)+1)^4 ≤ 1296*(2:ℚ)^a := by
        exact_mod_cast PrimePowerCaps.four_2 a
      linarith only [h]
    · have h : (27:ℚ)*((a:ℚ)+1)^4 ≤ 256*(3:ℚ)^a := by
        exact_mod_cast PrimePowerCaps.four_3 a
      linarith only [h]
    · have h : (25:ℚ)*((a:ℚ)+1)^4 ≤ 81*(5:ℚ)^a := by
        exact_mod_cast PrimePowerCaps.four_5 a
      linarith only [h]
    · have h : (7:ℚ)*((a:ℚ)+1)^4 ≤ 16*(7:ℚ)^a := by
        exact_mod_cast PrimePowerCaps.four_7 a
      linarith only [h]
    · have h : (11:ℚ)*((a:ℚ)+1)^4 ≤ 16*(11:ℚ)^a := by
        exact_mod_cast PrimePowerCaps.four_11 a
      linarith only [h]
    · have h : (13:ℚ)*((a:ℚ)+1)^4 ≤ 16*(13:ℚ)^a := by
        exact_mod_cast PrimePowerCaps.four_13 a
      linarith only [h]

theorem cap4_prod (s : Finset ℕ) : (∏ p ∈ s, cap4 p) ≤ 5091 := by
  have hsub : s.filter (fun p => p<17) ⊆ s := Finset.filter_subset _ _
  have heq : (∏ p ∈ s.filter (fun p => p<17), cap4 p) = ∏ p ∈ s, cap4 p := by
    apply Finset.prod_subset hsub
    intro p hp hn
    have hg : 17 ≤ p := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hp, by omega⟩)
    exact cap4_large p hg
  have hfilter : s.filter (fun p => p<17) = (Finset.range 17).filter (fun p => p∈s) := by
    ext p; simp [and_comm]
  rw [← heq, hfilter, Finset.prod_filter]
  refine le_trans (Finset.prod_le_prod (g := cap4) ?_ ?_) ?_
  · intro p hp; split
    · exact le_trans (by norm_num) (cap4_one p)
    · norm_num
  · intro p hp; split
    · exact le_rfl
    · exact cap4_one p
  · native_decide

theorem prime_factor_ratio (m p : ℕ) (hm : m≠0)
    (hpp : p∈m.primeFactors) (hlarge : 17≤p) :
    p * m.divisors.card^4 ≤ 81456*m := by
  let s := m.primeFactors.erase p
  have ha : 1 ≤ m.factorization p := by
    have hf : p ∈ m.factorization.support := by simpa only [Nat.support_factorization] using hpp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hf)
  have hpstrong : (p:ℚ)*((m.factorization p:ℚ)+1)^4 ≤ 16*(p:ℚ)^(m.factorization p) := by
    exact_mod_cast PrimePowerCaps.large_base_four_with_prime p (m.factorization p) (by omega) ha
  have hr : (∏ q ∈ s, ((m.factorization q:ℚ)+1)^4) ≤
        ∏ q ∈ s, cap4 q*(q:ℚ)^m.factorization q := by
    apply Finset.prod_le_prod
    · intro q hq; positivity
    · intro q hq
      exact bound4 q (m.factorization q) (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))
  rw [Finset.prod_mul_distrib] at hr
  have hprod_nonneg : 0 ≤ (∏ q ∈ s, ((m.factorization q:ℚ)+1)^4) := by positivity
  have hprod_nonneg' : 0 ≤ (∏ q ∈ s, cap4 q) * (∏ q ∈ s, (q:ℚ)^m.factorization q) := by
    apply mul_nonneg
    · exact Finset.prod_nonneg fun q _ => le_trans (by norm_num) (cap4_one q)
    · positivity
  have hmul := mul_le_mul hpstrong hr hprod_nonneg (by positivity : 0 ≤ 16*(p:ℚ)^m.factorization p)
  have hcap := cap4_prod s
  have hpprod : (p:ℚ)^m.factorization p * (∏ q ∈ s, (q:ℚ)^m.factorization q) = m := by
    dsimp [s]
    rw [Finset.mul_prod_erase m.primeFactors (fun q : ℕ => (q:ℚ)^m.factorization q) hpp]
    exact_mod_cast (show (∏ q ∈ m.primeFactors, q^m.factorization q) = m by
      rw [← Nat.prod_factorization_eq_prod_primeFactors]
      exact Nat.factorization_prod_pow_eq_self hm)
  have htprod : ((m.factorization p:ℚ)+1)^4 * (∏ q ∈ s, ((m.factorization q:ℚ)+1)^4) = (m.divisors.card:ℚ)^4 := by
    dsimp [s]
    rw [Finset.mul_prod_erase m.primeFactors (fun q : ℕ => ((m.factorization q:ℚ)+1)^4) hpp, Nat.card_divisors hm]
    push_cast
    rw [Finset.prod_pow]
  have hfin : (p:ℚ)*(m.divisors.card:ℚ)^4 ≤ 81456*(m:ℚ) := calc
    _ = ((p:ℚ)*((m.factorization p:ℚ)+1)^4) * (∏ q ∈ s, ((m.factorization q:ℚ)+1)^4) := by rw [← htprod]; ring
    _ ≤ (16*(p:ℚ)^m.factorization p) * ((∏ q ∈ s, cap4 q)*(∏ q ∈ s, (q:ℚ)^m.factorization q)) := hmul
    _ = 16*(∏ q ∈ s, cap4 q)*((p:ℚ)^m.factorization p * (∏ q ∈ s, (q:ℚ)^m.factorization q)) := by ring
    _ = 16*(∏ q ∈ s, cap4 q)*(m:ℚ) := by rw [hpprod]
    _ ≤ 81456*(m:ℚ) := by
      calc
        _ ≤ (16*5091)*(m:ℚ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by norm_num)) (by positivity)
        _ = _ := by norm_num
  exact_mod_cast hfin

end FactorPrimeBoundAux

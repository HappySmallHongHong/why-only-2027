import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace FactorBounds
set_option maxHeartbeats 2000000
open scoped BigOperators

def cap4 : ℕ → ℚ
  | 2 => 81/2
  | 3 => 256/27
  | 5 => 81/25
  | 7 => 16/7
  | 11 => 16/11
  | 13 => 16/13
  | _ => 1

def cap5 : ℕ → ℚ
  | 2 => 7^5/2^6
  | 3 => 5^5/3^4
  | 5 => 3^5/5^2
  | 7 => 3^5/7^2
  | 11 => 32/11
  | 13 => 32/13
  | 17 => 32/17
  | 19 => 32/19
  | 23 => 32/23
  | 29 => 32/29
  | 31 => 32/31
  | _ => 1

lemma cap4_one (p : ℕ) : 1 ≤ cap4 p := by
  unfold cap4
  split <;> norm_num
lemma cap5_one (p : ℕ) : 1 ≤ cap5 p := by
  unfold cap5
  split <;> norm_num
lemma cap4_large (p : ℕ) (hp : 17 ≤ p) : cap4 p = 1 := by
  unfold cap4
  split <;> first | rfl | omega
lemma cap5_large (p : ℕ) (hp : 32 ≤ p) : cap5 p = 1 := by
  unfold cap5
  split <;> first | rfl | omega

lemma step_four (a : ℕ) : ((a:ℚ)+2)^4 ≤ 16*((a:ℚ)+1)^4 := by
  exact_mod_cast (show (a+2)^4 ≤ 16*(a+1)^4 by
    have h := Nat.pow_le_pow_left (show a+2 ≤ 2*(a+1) by omega) 4
    simpa [mul_pow] using h)
lemma step_five (a : ℕ) : ((a:ℚ)+2)^5 ≤ 32*((a:ℚ)+1)^5 := by
  exact_mod_cast (show (a+2)^5 ≤ 32*(a+1)^5 by
    have h := Nat.pow_le_pow_left (show a+2 ≤ 2*(a+1) by omega) 5
    simpa [mul_pow] using h)
lemma step_four_small (a : ℕ) (ha : 5 ≤ a) : ((a:ℚ)+2)^4 ≤ 2*((a:ℚ)+1)^4 := by
  exact_mod_cast (show (a+2)^4 ≤ 2*(a+1)^4 by
    have h := Nat.pow_le_pow_left (show 6*(a+2) ≤ 7*(a+1) by omega) 4
    simp only [mul_pow] at h
    norm_num at h
    omega)
lemma step_five_small (a : ℕ) (ha : 7 ≤ a) : ((a:ℚ)+2)^5 ≤ 2*((a:ℚ)+1)^5 := by
  exact_mod_cast (show (a+2)^5 ≤ 2*(a+1)^5 by
    have h := Nat.pow_le_pow_left (show 8*(a+2) ≤ 9*(a+1) by omega) 5
    simp only [mul_pow] at h
    norm_num at h
    omega)

lemma bound4_base : ∀ p : Fin 17, ∀ a : Fin 6, Nat.Prime p.val →
    ((a.val:ℚ)+1)^4 ≤ cap4 p.val * (p.val:ℚ)^a.val := by native_decide
lemma bound5_base : ∀ p : Fin 32, ∀ a : Fin 8, Nat.Prime p.val →
    ((a.val:ℚ)+1)^5 ≤ cap5 p.val * (p.val:ℚ)^a.val := by native_decide

lemma bound4 (p a : ℕ) (hp : p.Prime) : ((a:ℚ)+1)^4 ≤ cap4 p * (p:ℚ)^a := by
  induction a with
  | zero => simpa using cap4_one p
  | succ a ih =>
    have haeq : ((a+1:ℕ):ℚ)+1 = (a:ℚ)+2 := by push_cast; ring
    change ((↑(a+1):ℚ)+1)^4 ≤ cap4 p * (p:ℚ)^(a+1)
    rw [haeq]
    by_cases hb : 17 ≤ p
    · have hpp : (16:ℚ) ≤ p := by exact_mod_cast (show 16 ≤ p by omega)
      have hnon : 0 ≤ cap4 p * (p:ℚ)^a := mul_nonneg (le_trans (by norm_num) (cap4_one p)) (by positivity)
      calc
        _ ≤ 16 * ((a:ℚ)+1)^4 := step_four a
        _ ≤ 16 * (cap4 p * (p:ℚ)^a) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ (p:ℚ) * (cap4 p * (p:ℚ)^a) := mul_le_mul_of_nonneg_right hpp hnon
        _ = _ := by rw [pow_succ]; ring
    · by_cases ha : 5 ≤ a
      · have hpp : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
        have hnon : 0 ≤ cap4 p * (p:ℚ)^a := mul_nonneg (le_trans (by norm_num) (cap4_one p)) (by positivity)
        calc
          _ ≤ 2 * ((a:ℚ)+1)^4 := step_four_small a ha
          _ ≤ 2 * (cap4 p * (p:ℚ)^a) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ ≤ (p:ℚ) * (cap4 p * (p:ℚ)^a) := mul_le_mul_of_nonneg_right hpp hnon
          _ = _ := by rw [pow_succ]; ring
      · have hpb : p < 17 := by omega
        have hab : a+1 < 6 := by omega
        have hbase := bound4_base (⟨p,hpb⟩ : Fin 17) (⟨a+1,hab⟩ : Fin 6) hp
        change ((↑(a+1):ℚ)+1)^4 ≤ cap4 p * (p:ℚ)^(a+1) at hbase
        rw [haeq] at hbase
        exact hbase

lemma bound5 (p a : ℕ) (hp : p.Prime) : ((a:ℚ)+1)^5 ≤ cap5 p * (p:ℚ)^a := by
  induction a with
  | zero => simpa using cap5_one p
  | succ a ih =>
    have haeq : ((a+1:ℕ):ℚ)+1 = (a:ℚ)+2 := by push_cast; ring
    change ((↑(a+1):ℚ)+1)^5 ≤ cap5 p * (p:ℚ)^(a+1)
    rw [haeq]
    by_cases hb : 32 ≤ p
    · have hpp : (32:ℚ) ≤ p := by exact_mod_cast hb
      have hnon : 0 ≤ cap5 p * (p:ℚ)^a := mul_nonneg (le_trans (by norm_num) (cap5_one p)) (by positivity)
      calc
        _ ≤ 32 * ((a:ℚ)+1)^5 := step_five a
        _ ≤ 32 * (cap5 p * (p:ℚ)^a) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ (p:ℚ) * (cap5 p * (p:ℚ)^a) := mul_le_mul_of_nonneg_right hpp hnon
        _ = _ := by rw [pow_succ]; ring
    · by_cases ha : 7 ≤ a
      · have hpp : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
        have hnon : 0 ≤ cap5 p * (p:ℚ)^a := mul_nonneg (le_trans (by norm_num) (cap5_one p)) (by positivity)
        calc
          _ ≤ 2 * ((a:ℚ)+1)^5 := step_five_small a ha
          _ ≤ 2 * (cap5 p * (p:ℚ)^a) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ ≤ (p:ℚ) * (cap5 p * (p:ℚ)^a) := mul_le_mul_of_nonneg_right hpp hnon
          _ = _ := by rw [pow_succ]; ring
      · have hpb : p < 32 := by omega
        have hab : a+1 < 8 := by omega
        have hbase := bound5_base (⟨p,hpb⟩ : Fin 32) (⟨a+1,hab⟩ : Fin 8) hp
        change ((↑(a+1):ℚ)+1)^5 ≤ cap5 p * (p:ℚ)^(a+1) at hbase
        rw [haeq] at hbase
        exact hbase

lemma cap4_prod (s : Finset ℕ) : (∏ p ∈ s, cap4 p) ≤ 5091 := by
  rw [← Finset.prod_filter_of_ne (p := fun p => p<17) (s := s) (f := cap4) (by
    intro p hp h; by_contra hn; exact h (cap4_large _ (by omega)))]
  have he : s.filter (fun p => p<17) = (Finset.range 17).filter (fun p => p∈s) := by
    ext p; simp [and_comm]
  rw [he, Finset.prod_filter]
  refine le_trans (Finset.prod_le_prod (g := cap4) ?_ ?_) ?_
  · intro p hp; split; exact le_trans (by norm_num) (cap4_one p); norm_num
  · intro p hp; split; exact le_rfl; exact cap4_one p
  · native_decide

lemma cap5_prod (s : Finset ℕ) : (∏ p ∈ s, cap5 p) ≤ 17600000 := by
  rw [← Finset.prod_filter_of_ne (p := fun p => p<32) (s := s) (f := cap5) (by
    intro p hp h; by_contra hn; exact h (cap5_large _ (by omega)))]
  have he : s.filter (fun p => p<32) = (Finset.range 32).filter (fun p => p∈s) := by
    ext p; simp [and_comm]
  rw [he, Finset.prod_filter]
  refine le_trans (Finset.prod_le_prod (g := cap5) ?_ ?_) ?_
  · intro p hp; split; exact le_trans (by norm_num) (cap5_one p); norm_num
  · intro p hp; split; exact le_rfl; exact cap5_one p
  · native_decide

lemma tau5_bound (m : ℕ) (hm : m≠0) : m.divisors.card ^ 5 ≤ 17600000*m := by
  have h : (∏ p ∈ m.primeFactors, (((m.factorization p+1)^5:ℕ):ℚ)) ≤
      ∏ p ∈ m.primeFactors, cap5 p*(p:ℚ)^(m.factorization p) := by
    apply Finset.prod_le_prod
    · intro p hp; positivity
    · intro p hp; exact_mod_cast bound5 p (m.factorization p) (Nat.prime_of_mem_primeFactors hp)
  rw [Finset.prod_mul_distrib] at h
  have hp : (∏ p ∈ m.primeFactors, (p:ℚ)^(m.factorization p)) = m := by
    exact_mod_cast (show (∏ p ∈ m.primeFactors, p^(m.factorization p)) = m by
      rw [← Nat.prod_factorization_eq_prod_primeFactors]; exact Nat.factorization_prod_pow_eq_self hm)
  rw [hp] at h
  have hc := cap5_prod m.primeFactors
  have hfin : (m.divisors.card:ℚ)^5 ≤ 17600000*m := by
    rw [Nat.card_divisors hm]
    push_cast
    rw [← Finset.prod_pow]
    push_cast at h
    exact h.trans (by gcongr)
  exact_mod_cast hfin

end FactorBounds

import OriginalFinal2027
import FastNativeCheck

namespace FastBridge
lemma primes_eq : FastSearch2027.primes = Search2027Core.primes := by native_decide
lemma small_eq (q : ℕ) : FastSearch2027.smallPrimes q = Search2027Core.smallPrimes q := by
  unfold FastSearch2027.smallPrimes Search2027Core.smallPrimes
  rw [primes_eq]
lemma strip_eq (p x : ℕ) : FastSearch2027.strip p x = Search2027Core.strip p x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [FastSearch2027.strip, Search2027Core.strip]
    split
    next hp => rw [ih (x/p) (Nat.div_lt_self hp.2.1 hp.1)]
    next hp => rfl
lemma stripAll_eq (ps : List ℕ) (x d : ℕ) : FastSearch2027.stripAll ps x d = Search2027Core.stripAll ps x d := by
  induction ps generalizing x d with
  | nil => rfl
  | cons p ps ih => simp only [FastSearch2027.stripAll, Search2027Core.stripAll, strip_eq, ih]
lemma remainder_eq (q x : ℕ) : FastSearch2027.remainderPow q x = Search2027Core.remainderPow q x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [FastSearch2027.remainderPow, Search2027Core.remainderPow]
    split
    next hp => rw [ih (x/q) (Nat.div_lt_self (Nat.lt_of_lt_of_le (by omega) hp.2) hp.1)]
    next hp => rfl
lemma H_eq (t : ℕ) : FastSearch2027.H t = Search2027Core.H t := rfl
lemma B_eq (t : ℕ) : FastSearch2027.B t = Search2027Core.B t := rfl
lemma U_eq (q x : ℕ) : FastSearch2027.U q x = Search2027Core.U q x := by
  unfold FastSearch2027.U Search2027Core.U
  simp only [small_eq,stripAll_eq, remainder_eq,H_eq]
lemma W_eq (q x : ℕ) : FastSearch2027.W q x = Search2027Core.W q x := by
  unfold FastSearch2027.W Search2027Core.W
  simp only [small_eq,stripAll_eq, remainder_eq,H_eq]
lemma pair_eq (m t i : ℕ) : FastSearch2027.testPair m t i = Search2027Core.testPair m t i := by
  simp only [FastSearch2027.testPair, Search2027Core.testPair,H_eq,U_eq,W_eq]
lemma test_eq (m t : ℕ) : FastSearch2027.test m t = Search2027Core.test m t := by
  simp only [FastSearch2027.test, Search2027Core.test,H_eq,B_eq,pair_eq]
lemma expsAux_eq (p m t e fuel : ℕ) : FastSearch2027.expsAux p m t e fuel = Search2027Core.expsAux p m t e fuel := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih => simp [FastSearch2027.expsAux, Search2027Core.expsAux,B_eq,show FastSearch2027.N=Search2027Core.N from rfl,ih]
lemma exps_eq (p m t : ℕ) : FastSearch2027.exps p m t = Search2027Core.exps p m t := expsAux_eq p m t 1 80
lemma scan_eq (m t : ℕ) (ps : List ℕ) : FastSearch2027.scan m t ps = Search2027Core.scan m t ps := by
  induction ps generalizing m t with
  | nil => exact test_eq m t
  | cons p ps ih => simp only [FastSearch2027.scan,Search2027Core.scan,B_eq,test_eq,exps_eq,ih]
lemma result_eq : FastSearch2027.result=Search2027Core.result := by
  unfold FastSearch2027.result Search2027Core.result
  rw [primes_eq,scan_eq]
end FastBridge

/-- The unique positive solution to the original ordered quadruple-count equation is 2027. -/
theorem original_equation_unique (n : ℕ) : OriginalFinal2027.OriginalSol n ↔ n = 2027 := by
  apply OriginalFinal2027.original_uniqueness_of_result
  rw [← FastBridge.result_eq]
  exact fast_result_true

#print axioms original_equation_unique

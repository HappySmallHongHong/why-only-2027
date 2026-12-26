import Mathlib.Tactic
import Search2027Core
import ArithmeticBounds

namespace Coverage2027
open Search2027Core

lemma Bmono : Monotone B := ArithmeticBounds.B_mono
lemma Bdouble (t : ℕ) : B (2*t) ≤ 16*B t := ArithmeticBounds.B_double t

lemma B_growth (p e t : ℕ) (hp : 17 ≤ p) : B ((e+1)*t) ≤ p^e * B t := by
  induction e with
  | zero => simp
  | succ e ih =>
    have harg : (e+1+1)*t ≤ 2*((e+1)*t) := by
      apply Nat.le_trans (Nat.mul_le_mul_right t (show e+1+1 ≤ 2*(e+1) by omega))
      rw [mul_assoc]
    calc
      B ((e+1+1)*t) ≤ B (2*((e+1)*t)) := Bmono harg
      _ ≤ 16* B ((e+1)*t) := Bdouble _
      _ ≤ 16*(p^e * B t) := Nat.mul_le_mul_left 16 ih
      _ ≤ p*(p^e*B t) := Nat.mul_le_mul_right _ (by omega)
      _ = p^(e+1)*B t := by rw [pow_succ]; ring

lemma B_increment (p e t : ℕ) (hp : 17≤p) : B ((e+1+1)*t) ≤ p*B ((e+1)*t) := by
  have harg : (e+1+1)*t ≤ 2*((e+1)*t) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  exact (Bmono harg).trans ((Bdouble _).trans (Nat.mul_le_mul_right _ (by omega)))

/-- Product of powers and corresponding product of exponent increments over a candidate prime suffix. -/
def value (ps : List ℕ) (f : ℕ → ℕ) := (ps.map (fun p => p^f p)).prod
def count (ps : List ℕ) (f : ℕ → ℕ) := (ps.map (fun p => f p+1)).prod

@[simp] lemma value_nil (f) : value [] f = 1 := rfl
@[simp] lemma count_nil (f) : count [] f = 1 := rfl
@[simp] lemma value_cons (p ps f) : value (p::ps) f = p^f p * value ps f := rfl
@[simp] lemma count_cons (p ps f) : count (p::ps) f = (f p+1)*count ps f := rfl

lemma value_pos (ps : List ℕ) (f : ℕ → ℕ) (h : ∀ p∈ps, 0<p) : 0<value ps f := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [value_cons]
    exact Nat.mul_pos (Nat.pow_pos (h p (by simp))) (ih (fun q hq => h q (by simp [hq])))

lemma count_pos (ps : List ℕ) (f : ℕ → ℕ) : 0<count ps f := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp only [count_cons]; positivity

lemma invalid_suffix (ps : List ℕ) (f : ℕ → ℕ) (m t : ℕ)
    (hp : ∀ p∈ps, 17≤p) (h : B t < m) : B (t * count ps f) < m * value ps f := by
  induction ps generalizing m t with
  | nil => simpa
  | cons p ps ih =>
    have hp' : 17≤p := hp p (by simp)
    have hnew : B ((f p+1)*t) < m*p^f p := by
      apply lt_of_le_of_lt (B_growth p (f p) t hp')
      rw [mul_comm m]
      exact Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by omega))
    have htail := ih (m*p^f p) ((f p+1)*t) (fun q hq => hp q (by simp [hq])) hnew
    simpa only [value_cons, count_cons, mul_assoc, mul_left_comm, mul_comm] using htail

lemma first_cutoff (ps : List ℕ) (f : ℕ → ℕ) (p m t : ℕ) (hp : 17≤p)
    (hall : ∀ q∈ps, p≤q) (hcut : B (2*t)<m*p)
    (hval : m*value ps f ≤ B (t*count ps f)) : value ps f = 1 ∧ count ps f = 1 := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    have hpq : p≤q := hall q (by simp)
    have hq : 17≤q := by omega
    by_cases hf : f q=0
    · simp only [value_cons, count_cons, hf, pow_zero, one_mul, zero_add] at hval ⊢
      exact ih (fun r hr => hall r (by simp [hr])) hval
    · obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hf
      have hb : B (2*t)<m*q := hcut.trans_le (Nat.mul_le_mul_left _ hpq)
      have harg : (a+1+1)*t ≤ (a+1)*(2*t) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      have hnew : B ((f q+1)*t) < m*q^f q := by
        rw [ha, Nat.succ_eq_add_one, pow_succ]
        calc
          _ ≤ B ((a+1)*(2*t)) := Bmono harg
          _ ≤ q^a*B (2*t) := B_growth q a (2*t) hq
          _ < q^a*(m*q) := Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos (by omega))
          _ = m*(q^a*q) := by ring
      have hbad := invalid_suffix qs f (m*q^f q) ((f q+1)*t) (fun r hr => by have h := hall r (by simp [hr]); omega) hnew
      have hval' : m*q^f q*value qs f ≤ B (((f q+1)*t)*count qs f) := by
        simpa only [value_cons, count_cons, mul_assoc, mul_left_comm, mul_comm] using hval
      exact False.elim (not_lt_of_ge hval' hbad)

lemma guard_prefix (p m t e f : ℕ) (hp : 2≤p) (hef : e≤f)
    (hn : m*p^f ≤ N)
    (hb : p≥17 → m*p^f ≤ B ((f+1)*t)) :
    m*p^e ≤ N ∧ (p≥17 → m*p^e ≤ B ((e+1)*t)) := by
  constructor
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hef)).trans hn
  · intro hp'
    by_contra he
    have hbad : B ((e+1)*t)<m*p^e := Nat.lt_of_not_ge he
    have hbad' : ∀ d : ℕ, B ((e+d+1)*t)<m*p^(e+d) := by
      intro d; induction d with
      | zero => simpa using hbad
      | succ d ih =>
        calc
          _ ≤ p*B ((e+d+1)*t) := by simpa only [Nat.succ_eq_add_one, add_assoc] using B_increment p (e+d) t hp'
          _ < p*(m*p^(e+d)) := Nat.mul_lt_mul_of_pos_left ih (by omega)
          _ = _ := by rw [show e+(d+1)=e+d+1 by omega, pow_succ]; ring
    have h := hbad' (f-e)
    have hh : e+(f-e)=f := by omega
    rw [hh] at h
    exact (not_lt_of_ge (hb hp')) h

lemma mem_expsAux (p m t start fuel e : ℕ) (hs : start≤e) (he : e<start+fuel)
    (hguard : ∀ j, start≤j → j≤e → m*p^j≤N ∧ (p≥17 → m*p^j≤B ((j+1)*t))) :
    e ∈ expsAux p m t start fuel := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    have hg := hguard start (by omega) hs
    rw [expsAux]
    have hd : ¬(m*p^start>N ∨ (p≥17 ∧ m*p^start>B ((start+1)*t))) := by
      push_neg
      exact ⟨hg.1, hg.2⟩
    rw [if_neg hd]
    by_cases h : e=start
    · simp [h]
    · exact List.mem_cons_of_mem _ (ih (start+1) (by omega) (by omega) (fun j hj hj' => hguard j (by omega) hj'))

lemma exponent_lt81 (p m e : ℕ) (hp : 2≤p) (hm : 0<m) (h : m*p^e≤N) : e<81 := by
  by_contra he
  have hpow : 2^81 ≤ p^e := (Nat.pow_le_pow_left hp 81).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hN : 2^81 > N := by decide
  have hm' : 1≤m := by omega
  have hpm : p^e ≤ m*p^e := by simpa using Nat.mul_le_mul_right (p^e) hm'
  omega

lemma mem_exps (p m t e : ℕ) (hp : 2≤p) (hm : 0<m) (he : 0<e)
    (hn : m*p^e≤N) (hb : p≥17 → m*p^e ≤ B ((e+1)*t)) : e ∈ exps p m t := by
  apply mem_expsAux
  · omega
  · have h := exponent_lt81 p m e hp hm hn; omega
  · exact fun j _ hj => guard_prefix p m t j e hp hj hn hb

/-- A true search result certifies every candidate from the factorization list.
    Pair-test soundness is established separately. -/
lemma scan_complete (ps : List ℕ) (f : ℕ → ℕ) (m t : ℕ)
    (hpos : ∀ p∈ps, 2≤p) (hsort : ps.Pairwise (·≤·)) (hm : 0<m)
    (hn : m*value ps f≤N) (hb : m*value ps f ≤ B (t*count ps f))
    (hscan : scan m t ps = true) : test (m*value ps f) (t*count ps f) = true := by
  induction ps generalizing m t with
  | nil => simpa using hscan
  | cons p ps ih =>
    have hp : 2≤p := hpos p (by simp)
    have hpall : ∀ q∈ps, p≤q := (List.pairwise_cons.mp hsort).1
    have hsort' := (List.pairwise_cons.mp hsort).2
    have hpos' : ∀ q∈ps, 2≤q := fun q hq => hpos q (by simp [hq])
    rw [scan] at hscan
    split at hscan
    next hc =>
      obtain ⟨hv,ht⟩ := first_cutoff (p::ps) f p m t hc.1 (fun q hq => by
        rw [List.mem_cons] at hq
        rcases hq with rfl|hq
        · exact le_rfl
        · exact hpall q hq) hc.2 hb
      simpa [hv,ht] using hscan
    next hc =>
      have hs : scan m t ps = true ∧ (exps p m t).all (fun e => scan (m*p^e) ((e+1)*t) ps) = true := by simpa using hscan
      by_cases hf : f p=0
      · simp only [value_cons,count_cons,hf,pow_zero,one_mul,zero_add] at hn hb ⊢
        exact ih m t hpos' hsort' hm hn hb hs.1
      · let m' := m*p^f p
        let t' := (f p+1)*t
        have hm' : 0<m' := Nat.mul_pos hm (Nat.pow_pos (by omega))
        have hn' : m'*value ps f≤N := by
          simpa only [m',value_cons,mul_assoc] using hn
        have hb' : m'*value ps f ≤ B (t'*count ps f) := by
          simpa only [m',t',value_cons,count_cons,mul_assoc,mul_left_comm,mul_comm] using hb
        have hmp : m'≤N := by
          have hv := value_pos ps f (fun q hq => by have hh := hpos' q hq; omega)
          have hh := Nat.mul_le_mul_left m' (show 1≤value ps f by omega)
          exact (show m'≤m'*value ps f by simpa using hh).trans hn'
        have hbp : p≥17 → m'≤B t' := by
          intro hp17
          by_contra hbad
          have hbad' := invalid_suffix ps f m' t' (fun q hq => hp17.trans (hpall q hq)) (Nat.lt_of_not_ge hbad)
          exact (not_lt_of_ge hb' hbad')
        have he := mem_exps p m t (f p) hp hm (by omega) hmp hbp
        have hs' : scan m' t' ps = true := List.all_eq_true.mp hs.2 _ he
        have hfin := ih m' t' hpos' hsort' hm' hn' hb' hs'
        simpa only [m',t',value_cons,count_cons,mul_assoc,mul_left_comm,mul_comm] using hfin

end Coverage2027

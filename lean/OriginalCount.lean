import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Tactic
import ArithmeticBounds

namespace OriginalCount
open ArithmeticBounds

def lowerDivs (m : ℕ) : Finset ℕ := m.divisors.filter (fun d => d ≤ m/d)
def upperDivs (m : ℕ) : Finset ℕ := m.divisors.filter (fun d => m/d ≤ d)

theorem lower_upper_equal (m : ℕ) (hm : m≠0) :
    (lowerDivs m).card = (upperDivs m).card := by
  apply Finset.card_bij' (fun a _ => m/a) (fun a _ => m/a)
  · intro a ha
    simp only [lowerDivs, Finset.mem_filter] at ha
    simp only [upperDivs, Finset.mem_filter]
    have hd := (Nat.mem_divisors.mp ha.1).1
    exact ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd, hm⟩, by rw [Nat.div_div_self hd hm]; exact ha.2⟩
  · intro a ha
    simp only [upperDivs, Finset.mem_filter] at ha
    simp only [lowerDivs, Finset.mem_filter]
    have hd := (Nat.mem_divisors.mp ha.1).1
    exact ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd, hm⟩, by rw [Nat.div_div_self hd hm]; exact ha.2⟩
  · intro a ha
    simp only [lowerDivs, Finset.mem_filter] at ha
    exact Nat.div_div_self (Nat.mem_divisors.mp ha.1).1 hm
  · intro a ha
    simp only [upperDivs, Finset.mem_filter] at ha
    exact Nat.div_div_self (Nat.mem_divisors.mp ha.1).1 hm

theorem lower_upper_union (m : ℕ) : lowerDivs m ∪ upperDivs m = m.divisors := by
  ext d
  simp only [lowerDivs,upperDivs,Finset.mem_union,Finset.mem_filter]
  constructor
  · rintro (h|h) <;> exact h.1
  · intro h
    rcases le_total d (m/d) with hh|hh
    · exact Or.inl ⟨h,hh⟩
    · exact Or.inr ⟨h,hh⟩

theorem lower_upper_inter_card_le_one (m : ℕ) :
    (lowerDivs m ∩ upperDivs m).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [lowerDivs,upperDivs,Finset.mem_inter,Finset.mem_filter] at ha hb
  have hda := (Nat.mem_divisors.mp ha.1.1).1
  have hdb := (Nat.mem_divisors.mp hb.1.1).1
  have hea : m/a=a := le_antisymm ha.2.2 ha.1.2
  have heb : m/b=b := le_antisymm hb.2.2 hb.1.2
  have hma := Nat.div_mul_cancel hda
  have hmb := Nat.div_mul_cancel hdb
  rw [hea] at hma
  rw [heb] at hmb
  nlinarith

theorem lower_card (m : ℕ) (hm : m≠0) :
    (lowerDivs m).card = (m.divisors.card+1)/2 := by
  have he := lower_upper_equal m hm
  have hu := Finset.card_union_add_card_inter (lowerDivs m) (upperDivs m)
  rw [lower_upper_union] at hu
  have hi := lower_upper_inter_card_le_one m
  omega

def weakPairs (s : Finset ℕ) : Finset (ℕ×ℕ) :=
  (s ×ˢ s).filter (fun x => x.1 ≤ x.2)
def revPairs (s : Finset ℕ) : Finset (ℕ×ℕ) :=
  (s ×ˢ s).filter (fun x => x.2 ≤ x.1)

theorem weak_rev_equal (s : Finset ℕ) : (weakPairs s).card = (revPairs s).card := by
  refine Finset.card_bij' (fun a _ => a.swap) (fun a _ => a.swap) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [weakPairs, Finset.mem_filter, Finset.mem_product] at ha
    simp only [revPairs,Finset.mem_filter,Finset.mem_product,Prod.fst_swap,Prod.snd_swap]
    exact ⟨⟨ha.1.2,ha.1.1⟩,ha.2⟩
  · intro a ha
    simp only [revPairs, Finset.mem_filter, Finset.mem_product] at ha
    simp only [weakPairs,Finset.mem_filter,Finset.mem_product,Prod.fst_swap,Prod.snd_swap]
    exact ⟨⟨ha.1.2,ha.1.1⟩,ha.2⟩
  · intro a ha; cases a; rfl
  · intro a ha; cases a; rfl

theorem weak_rev_inter (s : Finset ℕ) : (weakPairs s ∩ revPairs s).card = s.card := by
  refine Finset.card_bij' (fun a _ => a.1) (fun a _ => (a,a)) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [weakPairs,revPairs,Finset.mem_inter,Finset.mem_filter,Finset.mem_product] at ha
    exact ha.1.1.1
  · intro a ha
    simp [weakPairs,revPairs,ha]
  · intro a ha
    simp only [weakPairs,revPairs,Finset.mem_inter,Finset.mem_filter,Finset.mem_product] at ha
    exact Prod.ext rfl (le_antisymm ha.1.2 ha.2.2)
  · intro a ha; rfl

theorem weak_rev_union (s : Finset ℕ) : weakPairs s ∪ revPairs s = s ×ˢ s := by
  ext a
  simp only [weakPairs,revPairs,Finset.mem_union,Finset.mem_filter,Finset.mem_product]
  constructor
  · rintro (h|h) <;> exact h.1
  · intro h
    rcases le_total a.1 a.2 with hh|hh
    · exact Or.inl ⟨h,hh⟩
    · exact Or.inr ⟨h,hh⟩

theorem weak_card (s : Finset ℕ) : (weakPairs s).card = tri s.card := by
  have he := weak_rev_equal s
  have hu := Finset.card_union_add_card_inter (weakPairs s) (revPairs s)
  rw [weak_rev_union,Finset.card_product,weak_rev_inter] at hu
  have ht := two_tri s.card
  nlinarith

/-- All quadruples of nonnegative integers in [0,m] satisfying the original
    ordering and product requirements. For m>0 the two product equations
    imply each coordinate is positive. -/
def quadruples (m : ℕ) : Finset (ℕ×ℕ×ℕ×ℕ) :=
  ((Finset.range (m+1)) ×ˢ ((Finset.range (m+1)) ×ˢ
    ((Finset.range (m+1)) ×ˢ (Finset.range (m+1))))).filter
      (fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
        x.1*x.2.2.2=m ∧ x.2.1*x.2.2.1=m)

def originalF (m : ℕ) : ℕ := (quadruples m).card

theorem quadruple_projection (m : ℕ) (hm : m≠0) :
    (quadruples m).card = (weakPairs (lowerDivs m)).card := by
  refine Finset.card_bij' (fun x _ => (x.1,x.2.1))
    (fun x _ => (x.1,x.2,m/x.2,m/x.1)) ?_ ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨a,b,c,d⟩
    simp only [quadruples,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hx
    simp only [weakPairs,lowerDivs,Finset.mem_filter,Finset.mem_product]
    obtain ⟨_,hab,hbc,hcd,had,hbcm⟩ := hx
    have han : a≠0 := by intro h; subst a; simp at had; omega
    have hbn : b≠0 := by intro h; subst b; simp at hbcm; omega
    have hc : c=m/b := Nat.eq_div_of_mul_eq_right hbn hbcm
    have hd : d=m/a := Nat.eq_div_of_mul_eq_right han had
    have ha_mem : a ∈ m.divisors := Nat.mem_divisors.mpr ⟨⟨d,had.symm⟩,hm⟩
    have hb_mem : b ∈ m.divisors := Nat.mem_divisors.mpr ⟨⟨c,hbcm.symm⟩,hm⟩
    exact ⟨⟨⟨ha_mem,by omega⟩,⟨hb_mem,by omega⟩⟩,hab⟩
  · intro x hx
    rcases x with ⟨a,b⟩
    simp only [weakPairs,lowerDivs,Finset.mem_filter,Finset.mem_product] at hx
    simp only [quadruples,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    rcases hx with ⟨⟨⟨ha,hal⟩,⟨hb,hbl⟩⟩,hab⟩
    have had := (Nat.mem_divisors.mp ha).1
    have hbd := (Nat.mem_divisors.mp hb).1
    have ha' : 0<a := Nat.pos_of_mem_divisors ha
    have hb' : 0<b := Nat.pos_of_mem_divisors hb
    have ham := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) had
    have hbm := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hbd
    have hma := Nat.div_le_self m a
    have hmb := Nat.div_le_self m b
    refine ⟨⟨by omega,by omega,by omega,by omega⟩,hab,hbl,
      Nat.div_le_div_left hab ha',?_,?_⟩
    · rw [mul_comm, Nat.div_mul_cancel had]
    · rw [mul_comm, Nat.div_mul_cancel hbd]
  · intro x hx
    rcases x with ⟨a,b,c,d⟩
    simp only [quadruples,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hx
    have han : a≠0 := by intro h; subst a; simp at hx; omega
    have hbn : b≠0 := by intro h; subst b; simp at hx; omega
    have hc : c=m/b := Nat.eq_div_of_mul_eq_right hbn hx.2.2.2.2.2
    have hd : d=m/a := Nat.eq_div_of_mul_eq_right han hx.2.2.2.2.1
    simp only [hc,hd]
  · intro x hx
    rcases x with ⟨a,b⟩
    rfl

theorem originalF_eq (m : ℕ) (hm : m≠0) :
    originalF m = tri ((m.divisors.card+1)/2) := by
  unfold originalF
  rw [quadruple_projection m hm, weak_card, lower_card m hm]

/-- Every positive ordered quadruple from the original problem is counted
    by quadruples, since a factor of m is at most m. -/
theorem quadruples_iff (m a b c d : ℕ) (hm : m≠0) :
    (a,b,c,d) ∈ quadruples m ↔
      0<a ∧ a≤b ∧ b≤c ∧ c≤d ∧ a*d=m ∧ b*c=m := by
  simp only [quadruples,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  constructor
  · rintro ⟨_,hab,hbc,hcd,had,hbcm⟩
    have han : a≠0 := by intro h; subst a; simp at had; omega
    exact ⟨Nat.pos_of_ne_zero han,hab,hbc,hcd,had,hbcm⟩
  · rintro ⟨ha,hab,hbc,hcd,had,hbcm⟩
    have hdvd : d∣m := ⟨a, by rw [←had,mul_comm]⟩
    have hdm := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
    exact ⟨⟨by omega,by omega,by omega,by omega⟩,hab,hbc,hcd,had,hbcm⟩

end OriginalCount

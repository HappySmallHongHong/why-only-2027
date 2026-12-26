import OriginalCount
import Final2027

namespace OriginalFinal2027
open OriginalCount

/-- The original ordered-quadruple equation as given by the problem. -/
def OriginalSol (n : ℕ) : Prop :=
  0<n ∧ originalF n ^ 2 + originalF (n+1) ^ 2 + originalF (n+2) ^ 2 = n

theorem original_sol_iff (n : ℕ) : OriginalSol n ↔ Verify2027.Sol n := by
  unfold OriginalSol Verify2027.Sol Verify2027.H Verify2027.tau
  constructor
  · rintro ⟨hn,he⟩
    refine ⟨hn,?_⟩
    rw [originalF_eq n (by omega), originalF_eq (n+1) (by omega), originalF_eq (n+2) (by omega)] at he
    exact he
  · rintro ⟨hn,he⟩
    refine ⟨hn,?_⟩
    rw [originalF_eq n (by omega), originalF_eq (n+1) (by omega), originalF_eq (n+2) (by omega)]
    exact he

theorem original_uniqueness_of_result (h : Search2027Core.result=true) (n : ℕ) :
    OriginalSol n ↔ n=2027 :=
  (original_sol_iff n).trans (Final2027.uniqueness_of_result h n)

end OriginalFinal2027

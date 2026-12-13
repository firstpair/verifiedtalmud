import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 61b:3. Abaye objects to his interlocutor’s classifying himself among the middling.
MODEL: Represent rank by a nonnegative score and the speaker’s score s as the proposed lower boundary for middling status or better. Test the consequence for others under this explicit comparative assumption. The speaker has variant identifications.
-/
namespace Talmud.AbayeMiddleRank
open Catalog

def test (v : Person) (s x : Nat) := v=«abaye» ∧ (s≤x)

theorem criterion (s x y : Nat) (q : ¬test «abaye» s x) (_h : y≤x) :
    ¬test «abaye» s y ∧ y<s := by
  simp [test] at * <;> omega

theorem boundary (s x k : Nat) (_h : ¬test «abaye» s x) :
    test «abaye» (s-k) x ↔ s-x≤k := by
  simp [test] at * <;> omega

end Talmud.AbayeMiddleRank

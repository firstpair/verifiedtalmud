import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 63b:10. The onset pattern changes the status of items handled inside the period of sensation.
MODEL: Use an open interval to avoid deciding onset and end instants. Track handled items reached by the habitual onset, with no independent impurity.
-/
namespace Talmud.SensationIntervalPurity
open Catalog

def test (early : Prop) (a t b : Nat) := a<t ∧ t<b ∧ early

theorem criterion (a t b : Nat) :
    test True a t b ∧ ¬test False a t b ↔ a+1≤t ∧ t+1≤b := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) :
    (∃ t, test True a t b) ↔ a+2≤b := by
  simp [test]
  constructor
  · grind
  · intro q
    exact ⟨a+1,by omega⟩

end Talmud.SensationIntervalPurity

import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 17a:15-16. Two explanations of praise for the royal household distinguish daytime examination and an exceptional reason for a daytime practice.
MODEL: Test whether the praise can be explained by the proposed examination reading or by the concern about sleep in the reply, without deciding textual priority.
-/
namespace Talmud.HouseholdPraiseReadings
open Catalog

def test (e s : Prop) := e ∨ s

theorem criterion (e s : Prop) :
    test e s ∧ ¬test False s ↔ e ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (e s : Prop) :
    test e s ∧ test (¬e) s ↔ s := by
  simp [test] at * <;> grind

end Talmud.HouseholdPraiseReadings

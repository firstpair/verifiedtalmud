import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 36b:8-9. Six mixed three-day patterns are classified by the condition nearest delivery.
MODEL: Positive denotes rest. Restrict the test to mixed histories with at least one day of each kind, taking the final day as decisive. This formalizes the text alone.
-/
namespace Talmud.LastDayPattern
open Catalog

def test (a b c : Prop) := (¬a ∨ ¬b ∨ ¬c) ∧ (a ∨ b ∨ c) ∧ c

theorem criterion (a b c : Prop) :
    test a b c ∧ ¬test c b a ↔ ¬a ∧ c := by
  simp [test] at * <;> grind

theorem boundary (a c : Prop) :
    test a True c ∧ test a False c ↔ ¬a ∧ c := by
  simp [test] at * <;> grind

end Talmud.LastDayPattern

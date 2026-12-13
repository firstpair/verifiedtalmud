import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 11b:22. Rav Yehuda reads the competing post and beam requirements as addressing a closed alley.
MODEL: Compare the two schools through his report, assuming the other conditions of the alley are satisfied. The flag selects the conjunctive standard.
-/
namespace Talmud.ClosedAlleyPair
open Catalog

def test (v : Person) (s p b : Prop) := v=«rav-yehudah-b-yechezkel» ∧ ((s ∧ p ∧ b ∨ ¬s ∧ (p ∨ b)))

theorem criterion (p b : Prop) :
    test «rav-yehudah-b-yechezkel» False p b ∧ ¬test «rav-yehudah-b-yechezkel» True p b ↔ (p ↔ ¬b) := by
  simp [test] at * <;> grind

theorem boundary (s p b : Prop) (q : ¬test «rav-yehudah-b-yechezkel» s p b) :
    test «rav-yehudah-b-yechezkel» s True b ∧ test «rav-yehudah-b-yechezkel» s p True ↔ ¬s ∧ ¬p ∧ ¬b := by
  simp [test] at * <;> grind

end Talmud.ClosedAlleyPair

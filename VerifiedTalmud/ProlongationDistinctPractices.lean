import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 54b:22. Rav Yehuda enumerates prolonging prayer, the meal and private time.
MODEL: Test the distributive reading of his list against a hypothetical requirement to combine all three. The variables indicate whether the practices occur, not an empirical promise of longevity.
-/
namespace Talmud.ProlongationDistinctPractices
open Catalog

def test (v : Person) (d p t b : Prop) := v=«rav-yehudah-b-yechezkel» ∧ ((d ∧ (p ∨ t ∨ b) ∨ p ∧ t ∧ b))

theorem criterion (p t b : Prop) :
    test «rav-yehudah-b-yechezkel» True p t b ∧ ¬test «rav-yehudah-b-yechezkel» False p t b ↔ (p ∨ t ∨ b) ∧ (¬p ∨ ¬t ∨ ¬b) := by
  simp [test] at * <;> grind

theorem boundary (t b : Prop) :
    (test «rav-yehudah-b-yechezkel» True True t b ∧ ¬test «rav-yehudah-b-yechezkel» True False t b) ↔ ¬test «rav-yehudah-b-yechezkel» False False (¬t) (¬b) ∧ test «rav-yehudah-b-yechezkel» False True (¬t) (¬b) := by
  simp [test] at * <;> grind

end Talmud.ProlongationDistinctPractices

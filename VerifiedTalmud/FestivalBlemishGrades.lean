import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 26b:3-4. Abaye distinguishes three grades of examination by onset and birth.
MODEL: Model his initial reading alone before the challenge. Birth with the blemish is a separate class. Prior onset otherwise helps only retrospectively.
-/
namespace Talmud.FestivalBlemishGrades
open Catalog

def test (v : Person) (b p r : Prop) := v=«abaye» ∧ (b ∨ (p ∧ r))

theorem criterion (b p : Prop) :
    test «abaye» b p True ∧ ¬test «abaye» b p False ↔ ¬b ∧ p := by
  simp [test] at * <;> grind

theorem boundary (p r : Prop) :
    test «abaye» True p r ∧ ¬test «abaye» False p r ↔ ¬p ∨ ¬r := by
  simp [test] at * <;> grind

end Talmud.FestivalBlemishGrades

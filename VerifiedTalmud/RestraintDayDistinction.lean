import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 21a:1. A retrospective acceptance poses a challenge to Rabbah bar Rav Huna but not Rava unless Sabbath and festival restrictions differ.
MODEL: Compare transfer of an advance permission across the two days. The text’s acceptance after the event is held fixed and does not itself imply permission.
-/
namespace Talmud.RestraintDayDistinction
open Catalog

def test (v : Person) (p d : Prop) := v=«rava» ∧ ¬p ∨ v=«rabbah-b-rav-huna» ∧ (d → p)

theorem criterion (p d : Prop) :
    test «rava» p d ∧ test «rabbah-b-rav-huna» p d ↔ ¬p ∧ ¬d := by
  simp [test,«rava»,«rabbah-b-rav-huna»] at * <;> grind

theorem boundary (d : Prop) :
    (test «rabbah-b-rav-huna» False d ↔ test «rabbah-b-rav-huna» True d) ↔ ¬d := by
  simp [test,«rava»,«rabbah-b-rav-huna»] at * <;> grind

end Talmud.RestraintDayDistinction

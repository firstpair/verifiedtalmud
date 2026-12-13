import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 7b:9. Rava excludes a nighttime feast, answering the suggestion that study time could have been preserved by eating at night.
MODEL: Assume either a separately completed day feast or a separately completed night feast. Compare meeting the obligation with merely having celebrated.
-/
namespace Talmud.PurimNightAlternative
open Catalog

def test (v : Person) (d n r : Prop) := v=«rava» ∧ ((d ∨ n) ∧ (r → d))

theorem criterion (d n : Prop) :
    test «rava» d n False ∧ ¬test «rava» d n True ↔ ¬d ∧ n := by
  simp [test] at * <;> grind

theorem boundary (d n : Prop) (q : test «rava» d n True) :
    test «rava» d (¬n) True ∧ ¬test «rava» (¬d) True True := by
  simp [test] at * <;> grind

end Talmud.PurimNightAlternative

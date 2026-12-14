import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 41b:14-16. Rav Yosef’s division argument faces Rami bar Hama’s additional weight requirement.
MODEL: Exactly one strip needs a minimum. Require a minimum for division on the first strip and conditionally also for weight on the second, leaving the disputed weight premise open.
-/
namespace Talmud.StripMinimumConflict
open Catalog

def test (v w : Person) (d h a b : Prop) := v=«rav-yosef-b-chiyya» ∧ w=«rami-b-hama» ∧ ((a ↔ ¬b) ∧ (d → a) ∧ (h → b))

theorem criterion (d h a b : Prop) (q : test «rav-yosef-b-chiyya» «rami-b-hama» d h a b) (p : d) :
    a ∧ ¬b ∧ ¬h := by
  simp [test,«rav-yosef-b-chiyya»,«rami-b-hama»] at * <;> grind

theorem boundary (d h : Prop) :
    test «rav-yosef-b-chiyya» «rami-b-hama» d h True False ∨ test «rav-yosef-b-chiyya» «rami-b-hama» d h False True ↔ ¬(d ∧ h) := by
  simp [test,«rav-yosef-b-chiyya»,«rami-b-hama»] at * <;> grind

end Talmud.StripMinimumConflict

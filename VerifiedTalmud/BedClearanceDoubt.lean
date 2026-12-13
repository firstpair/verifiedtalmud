import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 25b:22. Rav Yosef frames the question to Rav Huna between the connected and separate cases. Rav Huna gives no ruling on the intermediate heights.
MODEL: Model the disputed interval only, in integral handbreadths. Do not assign a resolution to the middle.
-/
namespace Talmud.BedClearanceDoubt
open Catalog

def test (v : Person) (respondent : Person) (height : Nat) := v=«rav-yosef-b-chiyya» ∧ respondent=«rav-huna» ∧ ¬height<3 ∧ ¬10≤height

theorem criterion (h d : Nat) (k : test «rav-yosef-b-chiyya» «rav-huna» h) :
    test «rav-yosef-b-chiyya» «rav-huna» (h+d) ↔ d≤9-h := by
  simp [test,«rav-yosef-b-chiyya»,«rav-huna»] at * <;> grind

theorem boundary (h d : Nat) (k : test «rav-yosef-b-chiyya» «rav-huna» h) (q : d≤h) :
    test «rav-yosef-b-chiyya» «rav-huna» (h-d) ∧ test «rav-yosef-b-chiyya» «rav-huna» (h+d) ↔ d≤min (h-3) (9-h) := by
  simp [test,«rav-yosef-b-chiyya»,«rav-huna»] at * <;> grind

end Talmud.BedClearanceDoubt

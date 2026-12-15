import VerifiedTalmud.Catalog
/-! 113a:4. Hold fixed the marriage described in the question. The suggestion would match a rabbinic marriage with rabbinic teruma. The reply cites the risk of crossing into the independently excluded class. -/
namespace Talmud.TheTwoLevelsOfTerumaInTheObjection
open Catalog

def words : List String := ["גזירה", "שמא", "יאכיל", "חרש", "בפקחת", "וחרש", "בפקחת", "נמי", "ליכול", "בתרומה", "דרבנן", "גזירה", "דלמא", "אתי", "לאוכלה", "בתרומה", "דאורייתא"]

abbrev permitted (rabbinic precaution : Bool) := rabbinic && !precaution

theorem textualCase (r : Bool) :
    ((words.drop 5).take 6 = ["וחרש", "בפקחת", "נמי", "ליכול", "בתרומה", "דרבנן"] ∧
     (words.drop 11).take 6 = ["גזירה", "דלמא", "אתי", "לאוכלה", "בתרומה", "דאורייתא"]) ∧
    (permitted r false ≠ permitted r true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    ((words.drop 11).take 6 = ["גזירה", "דלמא", "אתי", "לאוכלה", "בתרומה", "דאורייתא"]) ∧
    (permitted false p = false ∧ permitted true p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheTwoLevelsOfTerumaInTheObjection

import VerifiedTalmud.Catalog
/-! 37a:1. Use the proposed reconstruction. Light fuel means straw or stubble. Cleared includes covering the coals with ash. Water distinguishes hot water from a cooked dish. Ask both whether the item may remain and whether it may be put back after removal. -/
namespace Talmud.StoveReturnDistinction
open Catalog

def words : List String := ["לעולם", "אימא", "לך", "להחזיר", "תנן", "וחסורי", "מיחסרא", "והכי", "קתני", "כירה", "שהסיקוה", "בקש", "ובגבבא", "מחזירין", "עליה", "תבשיל", "בגפת", "ובעצים", "לא", "יחזיר", "עד", "שיגרוף", "או", "עד", "שיתן", "את", "האפר", "אבל", "לשהות", "משהין", "אע\"פ", "שאינו", "גרוף", "ואינו", "קטום", "ומה", "הן", "משהין", "בית", "שמאי", "אומרים", "חמין", "אבל", "לא", "תבשיל", "ובית", "הלל", "אומרים", "חמין", "ותבשיל", "והך", "חזרה", "דאמרי", "לך", "לאו", "דברי", "הכל", "היא", "אלא", "מחלוקת", "בית", "שמאי", "ובית", "הלל", "שבית", "שמאי", "אומרים", "נוטלין", "ולא", "מחזירין", "ובית", "הלל", "אומרים", "אף", "מחזירין"]

abbrev leave (hillel water : Bool) := hillel || water
abbrev putBack (hillel lightFuel cleared : Bool) := hillel && (lightFuel || cleared)

theorem textualCase (water light cleared : Bool) :
    ((words.drop 16).take 11 = ["בגפת", "ובעצים", "לא", "יחזיר", "עד", "שיגרוף", "או", "עד", "שיתן", "את", "האפר"] ∧
     (words.drop 27).take 3 = ["אבל", "לשהות", "משהין"]) ∧
    ((leave true water = true ∧ leave false water = true ∧ putBack true light cleared = false ∧ putBack false light cleared = false) ↔ water = true ∧ light = false ∧ cleared = false) := by
  refine ⟨by decide, ?_⟩
  cases water <;> cases light <;> cases cleared <;> decide

theorem consequence (w l c : Bool) :
    ((words.drop 64).take 11 = ["שבית", "שמאי", "אומרים", "נוטלין", "ולא", "מחזירין", "ובית", "הלל", "אומרים", "אף", "מחזירין"]) ∧
    ((leave true w ≠ leave false w ∧ putBack true l c ≠ putBack false l c) ↔ w = false ∧ (l || c) = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> cases c <;> decide

end Talmud.StoveReturnDistinction

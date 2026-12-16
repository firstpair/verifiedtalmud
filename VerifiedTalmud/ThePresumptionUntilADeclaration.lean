import VerifiedTalmud.Catalog
/-! 16b:8. Track persistence of the prior presumption of impurity in the husband case. The separate rule for handling pure items is outside this test. The declaration ends reliance on the prior impure status. The flag tracks only that particular presumption. -/
namespace Talmud.ThePresumptionUntilADeclaration
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "בד\"א", "לטהרות", "אבל", "לבעלה", "מותרת", "ובד\"א", "שהניחה", "בחזקת", "טהרה", "אבל", "הניחה", "בחזקת", "טמאה", "לעולם", "היא", "בחזקתה", "עד", "שתאמר", "לו", "טהורה", "אני"]

abbrev retains109 (priorImpure declaresPure : Bool) := priorImpure && !declaresPure

theorem textualCase (p : Bool) :
    ((words.drop 9).take 3 = ["שהניחה", "בחזקת", "טהרה"] ∧
     (words.drop 12).take 12 = ["אבל", "הניחה", "בחזקת", "טמאה", "לעולם", "היא", "בחזקתה", "עד", "שתאמר", "לו", "טהורה", "אני"]) ∧
    (retains109 p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    ((words.drop 14).take 10 = ["בחזקת", "טמאה", "לעולם", "היא", "בחזקתה", "עד", "שתאמר", "לו", "טהורה", "אני"]) ∧
    (retains109 p true ≠ retains109 p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThePresumptionUntilADeclaration

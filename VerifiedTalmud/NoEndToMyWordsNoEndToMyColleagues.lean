import VerifiedTalmud.Catalog
/-! 58b:14–15. The flags mark the stringent view and that drops of louse blood are on the bed. Since every bed has such drops, on the stringent view no woman would remain pure for her husband. The flags mark the colleague’s lenient view and that blood is on the sheet. On the lenient view every woman stays pure despite the drops on every sheet, so the rule could never declare anyone impure. -/
namespace Talmud.NoEndToMyWordsNoEndToMyColleagues
open Catalog

def paragraph14 : List String := ["לדברי", "אין", "קץ", "שאין", "לך", "אשה", "שטהורה", "לבעלה", "שאין", "לך", "כל", "מטה", "ומטה", "שאין", "בה", "כמה", "טיפי", "דם", "מאכולת"]
def paragraph15 : List String := ["לדברי", "חברי", "אין", "סוף", "שאין", "לך", "אשה", "שאינה", "טהורה", "לבעלה", "שאין", "לך", "כל", "סדין", "וסדין", "שאין", "בו", "כמה", "טיפי", "דם"]

def words : List String := paragraph14 ++ paragraph15
abbrev pureForHusband (stringentView bloodOnBed : Bool) : Bool := !(stringentView && bloodOnBed)
abbrev pureBySheet (lenientView bloodOnSheet : Bool) : Bool := lenientView || !bloodOnSheet

theorem textualCase (s b : Bool) :
    ((words.drop 0).take 3 = ["לדברי", "אין", "קץ"]) ∧
    (pureForHusband s b = false ↔ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 19).take 4 = ["לדברי", "חברי", "אין", "סוף"]) ∧
    (pureBySheet true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.NoEndToMyWordsNoEndToMyColleagues

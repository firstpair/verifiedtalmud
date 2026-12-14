import VerifiedTalmud.Catalog
/-! 41a:7–8. A true flag marks an intentional act. A true flag means he was warned and accepted it. Rav Aḥa son of Rava asks the question. -/
namespace Talmud.AcceptedWarningApostate
open Catalog

def paragraph7 : List String := ["ת\"ש", "המטמא", "והמדמע", "והמנסך", "בשוגג", "פטור", "במזיד", "חייב", "הכא", "נמי", "בישראל", "מומר"]
def paragraph8 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "התרו", "בו", "וקבל", "עליו", "התראה", "מאי", "אמר", "ליה", "התיר", "עצמו", "למיתה", "קאמרת", "אין", "לך", "מומר", "גדול", "מזה:"]

def words : List String := paragraph7 ++ paragraph8
abbrev liable (intentional : Bool) := intentional
abbrev apostate (acceptedWarning : Bool) := acceptedWarning

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 15).take 3 = ["אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 19).take 1 = ["אשי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 1).take 7 = ["המטמא", "והמדמע", "והמנסך", "בשוגג", "פטור", "במזיד", "חייב"]) ∧
    (liable i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 28).take 4 = ["התיר", "עצמו", "למיתה", "קאמרת"]) ∧
    (apostate a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.AcceptedWarningApostate

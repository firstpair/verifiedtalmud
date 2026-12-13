import VerifiedTalmud.Catalog
/-! 12a:10–13. The first calculation uses eleven plus fifteen and the second twelve plus fourteen. Both yield twenty-six before the adjustment, and twenty-five after it. Across either chronology a common subtraction producing twenty-five must remove exactly one year. -/
namespace Talmud.TheTwoExileYearCalculations
open Catalog

def paragraph10 : List String := ["א\"ה", "בעשרים", "וחמש", "שנה", "עשרים", "ושש", "הויין", "דאמר", "מר", "גלו", "בשבע", "גלו", "בשמונה"]
def paragraph11 : List String := ["גלו", "בי\"ח", "גלו", "בי\"ט"]
def paragraph12 : List String := ["משב", "ועד", "תמני", "סרי", "חד", "סרי", "וחמש", "עשרה", "עשרים", "ושית", "הויא"]
def paragraph13 : List String := ["אמר", "לך", "רבינא", "ולדידך", "מי", "ניחא", "מכדי", "גלו", "נמי", "בתשע", "עשרה", "משב", "ועד", "תשסרי", "תרתי", "סרי", "וארבע", "סרי", "עשרים", "ושית", "הויין", "אלא", "מאי", "אית", "לך", "למימר", "לבר", "משתא", "דגלו", "בה", "לדידי", "נמי", "לבר", "משתא", "דגלו", "בה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def countYears (endYear following excluded : Nat) := endYear - 7 + following - excluded

theorem textualCase  :
    ((words.drop 17).take 6 = ["משב", "ועד", "תמני", "סרי", "חד", "סרי"] ∧
     (words.drop 39).take 5 = ["משב", "ועד", "תשסרי", "תרתי", "סרי"] ∧
     (words.drop 54).take 4 = ["לבר", "משתא", "דגלו", "בה"]) ∧
    (countYears 18 15 0 = 26 ∧ countYears 19 14 0 = 26 ∧ countYears 18 15 1 = 25 ∧ countYears 19 14 1 = 25) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x : Nat) :
    ((words.drop 4).take 3 = ["עשרים", "ושש", "הויין"] ∧
     (words.drop 44).take 5 = ["וארבע", "סרי", "עשרים", "ושית", "הויין"] ∧
     (words.drop 58).take 6 = ["לדידי", "נמי", "לבר", "משתא", "דגלו", "בה"]) ∧
    ((countYears 18 15 x = 25 ∨ countYears 19 14 x = 25) ↔ x = 1) := by
  refine ⟨by decide, ?_⟩
  unfold countYears
  omega

end Talmud.TheTwoExileYearCalculations

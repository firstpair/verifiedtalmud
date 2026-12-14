import VerifiedTalmud.Catalog
/-! 43b:1–2. The first flag marks Beit Shammai’s view, the second a decrease in the deposit. On an increase both agree; they dispute only a decrease. The first flag marks Beit Shammai’s view, the second an act that causes a loss. Beit Hillel require a loss. -/
namespace Talmud.MisappropriationAndLoss
open Catalog

def paragraph1 : List String := ["אלא", "פשיטא", "כשעת", "הוצאה", "מבית", "בעלים", "לימא", "רבה", "דאמר", "כבית", "שמאי", "אמר", "לך", "רבה", "ביתר", "כולי", "עלמא", "לא", "פליגי", "כי", "פליגי", "בחסר"]
def paragraph2 : List String := ["ב\"ש", "סברי", "שליחות", "יד", "אינה", "צריכה", "חסרון", "וכי", "חסר", "ברשותא", "דידיה", "חסר", "וב\"ה", "סברי", "שליחות", "יד", "צריכה", "חסרון", "וכי", "חסר", "ברשותא", "דמריה", "חסר"]

def words : List String := paragraph1 ++ paragraph2
abbrev baileeBearsDecrease (shammai decreased : Bool) : Bool := shammai && decreased
abbrev misappropriated (shammai lossCaused : Bool) : Bool := shammai || lossCaused

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 11).take 3 = ["אמר", "לך", "רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 14).take 8 = ["ביתר", "כולי", "עלמא", "לא", "פליגי", "כי", "פליגי", "בחסר"]) ∧
    (baileeBearsDecrease true true = true ∧ baileeBearsDecrease false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 36).take 4 = ["שליחות", "יד", "צריכה", "חסרון"]) ∧
    (misappropriated false l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MisappropriationAndLoss

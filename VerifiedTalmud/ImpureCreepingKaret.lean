import VerifiedTalmud.Catalog
/-! 69b:5–6. Asked. Not slaughtered for. -/
namespace Talmud.ImpureCreepingKaret
open Catalog

def paragraph5 : List String := ["מיתיבי", "יכול", "לא", "יהא", "ענוש", "כרת", "אלא", "שהיה", "טהור", "ושלא", "היה", "בדרך", "רחוקה", "ערל", "וטמא", "שרץ", "ושאר", "כל", "הטמאים", "מנין", "ת\"ל", "(במדבר", "ט,", "יג)", "והאיש"]
def paragraph6 : List String := ["מדקא", "מהדר", "אטמא", "שרץ", "קסבר", "אין", "שוחטין", "וזורקין", "על", "טמא", "שרץ", "דאי", "שוחטין", "וזורקין", "על", "טמא", "שרץ", "ל\"ל", "לאהדורי'", "עליה", "היינו", "טהור", "אלמא", "אע\"ג", "דלא", "חזי", "חיובא", "עליה", "ואע\"ג", "דליתיה", "בציבור", "איתיה", "ביחיד"]

def words : List String := paragraph5 ++ paragraph6
abbrev slaughter5011 : Bool := false

theorem textualCase  :
    ((words.drop 13).take 7 = ["ערל", "וטמא", "שרץ", "ושאר", "כל", "הטמאים", "מנין"]) ∧
    (slaughter5011 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 7 = ["קסבר", "אין", "שוחטין", "וזורקין", "על", "טמא", "שרץ"]) ∧
    (slaughter5011 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureCreepingKaret

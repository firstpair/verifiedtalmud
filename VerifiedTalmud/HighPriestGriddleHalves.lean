import VerifiedTalmud.Catalog
/-! 50b:4–5. Measure in halves of a tenth: one in the morning and one in the afternoon. Two whole tenths are brought, one by each priest. Two halves are offered and two are lost. -/
namespace Talmud.HighPriestGriddleHalves
open Catalog

def paragraph4 : List String := ["מתני׳", "חביתי", "כ\"ג", "לא", "היו", "באין", "חצאין", "אלא", "מביא", "עשרון", "שלם", "וחוצהו", "מקריב", "מחצה", "בבקר", "ומחצה", "בין", "הערבים"]
def paragraph5 : List String := ["כהן", "שמביא", "מחצה", "שחרית", "ומת", "ומינו", "כהן", "אחר", "תחתיו", "לא", "יביא", "חצי", "עשרון", "מביתו", "וחצי", "עשרונו", "של", "ראשון", "אלא", "מביא", "עשרון", "שלם", "(מחצה)", "וחוצהו", "מקריב", "מחצה", "ומחצה", "אבד", "נמצאו", "שני", "חצאין", "קריבין", "ושני", "חצאין", "אובדין:"]

def words : List String := paragraph4 ++ paragraph5


theorem textualCase (morning afternoon : Nat) :
    ((words.drop 12).take 6 = ["מקריב", "מחצה", "בבקר", "ומחצה", "בין", "הערבים"]) ∧
    (morning = 1 → afternoon = 1 → morning + afternoon = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (offered lost : Nat) :
    ((words.drop 46).take 7 = ["נמצאו", "שני", "חצאין", "קריבין", "ושני", "חצאין", "אובדין:"]) ∧
    (offered = 2 → lost = 2 → offered + lost = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HighPriestGriddleHalves

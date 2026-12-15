import VerifiedTalmud.Catalog
/-! 136a:4–7. Compare alternative sales with a surviving son and distinguish the two periods by the father’s lifetime. Track ownership of the underlying property and enjoyment of its produce in that order before any sale. -/
namespace Talmud.TwoSalesAndTheFathersLifetime
open Catalog

def paragraph4 : List String := ["הכותב", "נכסיו", "לבנו", "לאחר", "מותו", "האב", "אינו", "יכול", "למכור", "מפני", "שהן", "כתובין", "לבן", "והבן", "אינו", "יכול", "למכור", "מפני", "שהן", "ברשות", "האב"]
def paragraph5 : List String := ["מכר", "האב", "מכורים", "עד", "שימות", "מכר", "הבן", "אין", "ללוקח", "בהן", "כלום", "עד", "שימות", "האב:"]
def paragraph6 : List String := ["גמ׳", "וכי", "כתב", "מהיום", "ולאחר", "מיתה", "מאי", "הוי", "הא", "תנן", "מהיום", "ולאחר", "מיתה", "גט", "ואינו", "גט", "ואם", "מת", "חולצת", "ולא", "מתייבמת"]
def paragraph7 : List String := ["התם", "מספקא", "לן", "אי", "תנאה", "הוי", "אי", "חזרה", "הוי", "אבל", "הכא", "הכי", "קאמר", "ליה", "גופא", "קני", "מהיום", "פירא", "לאחר", "מיתה:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev buyerUse (fromFather alive : Bool) := fromFather == alive
abbrev sonRights (alive : Bool) := (true, !alive)

theorem textualCase (a : Bool) :
    ((words.drop 21).take 14 = ["מכר", "האב", "מכורים", "עד", "שימות", "מכר", "הבן", "אין", "ללוקח", "בהן", "כלום", "עד", "שימות", "האב:"]) ∧
    (buyerUse true a = !buyerUse false a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 70).take 6 = ["גופא", "קני", "מהיום", "פירא", "לאחר", "מיתה:"]) ∧
    ((sonRights a).1 ≠ (sonRights a).2 ↔ buyerUse true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoSalesAndTheFathersLifetime

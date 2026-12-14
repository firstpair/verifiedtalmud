import VerifiedTalmud.Catalog
/-! 85a:11–13. The flag marks that the husband is alive; he is under an obligation to divorce her. It speaks of the time after the husband’s death. -/
namespace Talmud.MaintenanceInAForbiddenMarriage
open Catalog

def paragraph11 : List String := ["בעא", "מיניה", "רבי", "אלעזר", "מרבי", "יוחנן", "אלמנה", "לכ\"ג", "גרושה", "וחלוצה", "לכהן", "הדיוט", "יש", "להן", "מזונות", "או", "אין", "להן", "מזונות", "היכי", "דמי", "אילימא", "דיתבה", "תותיה", "בעמוד", "והוצא", "קאי", "מזונות", "אית", "לה", "לא", "צריכא", "שהלך", "הוא", "למדינת", "הים", "ולותה", "ואכלה", "מאי"]
def paragraph12 : List String := ["מזוני", "תנאי", "כתובה", "נינהו", "מדאית", "לה", "כתובה", "אית", "לה", "מזוני", "או", "דלמא", "כתובה", "דלמשקל", "ומיפק", "אית", "לה", "מזוני", "דלמא", "תיעכב", "גביה", "לית", "לה", "א\"ל", "לית", "לה"]
def paragraph13 : List String := ["והתניא", "יש", "לה", "כי", "תניא", "ההיא", "לאחר", "מיתה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev maintenance (husbandAlive : Bool) := !husbandAlive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 6 = ["בעא", "מיניה", "רבי", "אלעזר", "מרבי", "יוחנן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["מרבי", "יוחנן", "אלמנה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 7 = ["שהלך", "הוא", "למדינת", "הים", "ולותה", "ואכלה", "מאי"]) ∧
    (maintenance a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 68).take 5 = ["כי", "תניא", "ההיא", "לאחר", "מיתה"]) ∧
    (maintenance false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MaintenanceInAForbiddenMarriage

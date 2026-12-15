import VerifiedTalmud.Catalog
/-! 75b:6–7. The first flag marks that he admitted the theft, the second that witnesses proved the slaughter or sale. Once he admitted the theft he is exempt, since the Torah imposes a full fourfold or fivefold payment and not a partial one. Five for an ox and four for a sheep; a payment of four for an ox or of three for a sheep is not imposed, so a partial liability does not arise. -/
namespace Talmud.AdmittedTheftAndTheFourfoldFine
open Catalog

def paragraph6 : List String := ["אמרי", "לא", "היא", "גופה", "קמ\"ל", "דכיון", "דאמר", "גנבתי", "אע\"ג", "דאמר", "לא", "טבחתי", "ולא", "מכרתי", "ובאו", "עדים", "שטבח", "ומכר", "פטור", "מאי", "טעמא"]
def paragraph7 : List String := ["תשלומי", "(ארבע)", "חמשה", "אמר", "רחמנא", "ולא", "תשלומי", "ארבעה", "ולא", "תשלומי", "שלשה"]

def words : List String := paragraph6 ++ paragraph7
abbrev finePays (admittedTheft slaughterWitnessed : Bool) : Bool := !admittedTheft && slaughterWitnessed
abbrev fineMultiple (ox : Bool) : Nat := if ox then 5 else 4

theorem textualCase (s : Bool) :
    ((words.drop 5).take 3 = ["דכיון", "דאמר", "גנבתי"]) ∧
    (finePays true s = false ∧ finePays false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 26).take 6 = ["ולא", "תשלומי", "ארבעה", "ולא", "תשלומי", "שלשה"]) ∧
    (fineMultiple true = 5 ∧ fineMultiple false = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdmittedTheftAndTheFourfoldFine

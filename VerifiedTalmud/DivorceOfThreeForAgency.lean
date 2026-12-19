import VerifiedTalmud.Catalog
/-! 71b:14. Cannot appoint another to write. Forms a court with appointment power. -/
namespace Talmud.DivorceOfThreeForAgency
open Catalog

def words : List String := ["אלא", "הכא", "במאי", "עסקינן", "דלא", "אמר", "לבי", "תלתא", "א\"ה", "עד", "שיאמר", "לשלשה", "מיבעי", "ליה"]

abbrev canAppointAgent4444 (listeners : Nat) : Bool := listeners ≥ 3

theorem textualCase  :
    ((words.drop 4).take 4 = ["דלא", "אמר", "לבי", "תלתא"]) ∧
    (canAppointAgent4444 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["עד", "שיאמר", "לשלשה", "מיבעי", "ליה"]) ∧
    (canAppointAgent4444 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DivorceOfThreeForAgency

import VerifiedTalmud.Catalog
/-! 21a:1. Witnesses. Paid. -/
namespace Talmud.AskWitnessesIfPaid
open Catalog

def words : List String := ["דשיילינן", "להו", "לסהדי", "אי", "פרוע", "אי", "לא", "פרוע"]

abbrev asked5550 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["דשיילינן", "להו", "לסהדי"]) ∧
    (asked5550 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["אי", "פרוע", "אי", "לא", "פרוע"]) ∧
    (asked5550 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AskWitnessesIfPaid

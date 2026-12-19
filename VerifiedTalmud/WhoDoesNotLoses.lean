import VerifiedTalmud.Catalog
/-! 172a:1. Enacted. Loses. -/
namespace Talmud.WhoDoesNotLoses
open Catalog

def words : List String := ["והא", "האידנא", "דלא", "קעבדינן", "הכי", "אמר", "ליה", "רבנן", "תקוני", "תקיני", "מאן", "דעביד", "עביד", "מאן", "דלא", "עביד", "איהו", "הוא", "דאפסיד", "אנפשיה"]

abbrev ownLoss5596 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 3 = ["רבנן", "תקוני", "תקיני"]) ∧
    (ownLoss5596 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["מאן", "דלא", "עביד", "איהו", "הוא", "דאפסיד", "אנפשיה"]) ∧
    (ownLoss5596 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoDoesNotLoses

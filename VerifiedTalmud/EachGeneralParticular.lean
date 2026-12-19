import VerifiedTalmud.Catalog
/-! 63a:1. Separately. Not. -/
namespace Talmud.EachGeneralParticular
open Catalog

def words : List String := ["דהא", "כל", "חד", "וחד", "כלל", "ופרט", "באפי", "נפשיה", "דרשינן", "ליה", "אבל", "עופות", "לא"]

abbrev birds5597 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 10 = ["דהא", "כל", "חד", "וחד", "כלל", "ופרט", "באפי", "נפשיה", "דרשינן", "ליה"]) ∧
    (birds5597 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 3 = ["אבל", "עופות", "לא"]) ∧
    (birds5597 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EachGeneralParticular

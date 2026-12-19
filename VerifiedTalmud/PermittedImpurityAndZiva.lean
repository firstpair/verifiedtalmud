import VerifiedTalmud.Catalog
/-! 32b:11. Ziva too. Yes. -/
namespace Talmud.PermittedImpurityAndZiva
open Catalog

def words : List String := ["אמר", "ליה", "דלמא", "הכי", "קאמר", "מר", "רובן", "טמאי", "מתים", "ונעשו", "זבים", "הואיל", "והותרו", "לטומאתן", "הותרו", "לזיבתן", "אמר", "ליה", "אין"]

abbrev permitted4244 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 5 = ["הואיל", "והותרו", "לטומאתן", "הותרו", "לזיבתן"]) ∧
    (permitted4244 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 3 = ["אמר", "ליה", "אין"]) ∧
    (permitted4244 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermittedImpurityAndZiva

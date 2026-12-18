import VerifiedTalmud.Catalog
/-! 21a:1. The reference for Sharon wine is new and undiluted. Restrict the model to these two dimensions of the color standard. Hold age fixed while comparing the two dilution states. -/
namespace Talmud.TheSharonWineComparison
open Catalog

def words : List String := ["השרוני", "נידון", "ככרמלי", "חי", "ולא", "מזוג", "חדש", "ולא", "ישן"]

abbrev matches2076 (diluted old : Bool) := !diluted && !old

theorem textualCase (d o : Bool) :
    ((words.drop 0).take 9 = ["השרוני", "נידון", "ככרמלי", "חי", "ולא", "מזוג", "חדש", "ולא", "ישן"]) ∧
    (matches2076 d o = false ↔ d = true ∨ o = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 3).take 6 = ["חי", "ולא", "מזוג", "חדש", "ולא", "ישן"]) ∧
    (matches2076 true o = matches2076 false o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TheSharonWineComparison

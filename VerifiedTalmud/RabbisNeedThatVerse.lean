import VerifiedTalmud.Catalog
/-! 4b:12. Need it. Something else. -/
namespace Talmud.RabbisNeedThatVerse
open Catalog

def words : List String := ["ורבנן", "ההוא", "מיבעי", "ליה"]

abbrev needed4211 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ורבנן"]) ∧
    (needed4211 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["ההוא", "מיבעי", "ליה"]) ∧
    (needed4211 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbisNeedThatVerse

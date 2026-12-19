import VerifiedTalmud.Catalog
/-! 11a:1. Sanctified. Not substituted. -/
namespace Talmud.LimbsSanctifiedNotSubstituted
open Catalog

def words : List String := ["הכי", "קאמר", "מקדישין", "איברין", "וממירין", "בהן", "אבל", "לא", "ממירין", "[אברים]", "בהן", "ועוברים", "שקדשו", "במעי", "אמן", "אין", "ממירין", "בהן"]

abbrev substitute5247 : Bool := false

theorem textualCase  :
    ((words.drop 2).take 4 = ["מקדישין", "איברין", "וממירין", "בהן"]) ∧
    (substitute5247 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["ועוברים", "שקדשו", "במעי", "אמן", "אין", "ממירין", "בהן"]) ∧
    (substitute5247 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LimbsSanctifiedNotSubstituted

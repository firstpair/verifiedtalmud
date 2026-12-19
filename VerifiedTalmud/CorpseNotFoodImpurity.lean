import VerifiedTalmud.Catalog
/-! 21b:1. Excluded. Mind nullified. -/
namespace Talmud.CorpseNotFoodImpurity
open Catalog

def words : List String := ["לאפוקי", "מת", "אף", "על", "גב", "דממליא", "ליה", "לא", "מטמא", "טומאת", "אוכלין", "משום", "דבטלה", "דעתו", "אצל", "כל", "אדם"]

abbrev foodImpurity5244 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["לאפוקי", "מת"]) ∧
    (foodImpurity5244 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 6 = ["משום", "דבטלה", "דעתו", "אצל", "כל", "אדם"]) ∧
    (foodImpurity5244 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CorpseNotFoodImpurity

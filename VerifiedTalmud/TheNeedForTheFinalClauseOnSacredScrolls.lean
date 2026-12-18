import VerifiedTalmud.Catalog
/-! 3a:12. Hold the ordinary requirements for consensual division fixed. Model the single scroll of sacred writings singled out by the aligned explanation. Compare a simplified consent rule with the rule including the exception. Passing this test alone grants no permission in other cases. -/
namespace Talmud.TheNeedForTheFinalClauseOnSacredScrolls
open Catalog

def words : List String := ["ליתני", "האי", "ולא", "ליתני", "האי", "סיפא", "אצטריכא", "ליה", "ובכתבי", "הקדש", "אע\"פ", "ששניהם", "רוצים", "לא", "יחלוקו):"]

abbrev divide1549 (sacred oneScroll agree : Bool) := agree && !(sacred && oneScroll)

theorem textualCase (s o : Bool) :
    ((words.drop 8).take 7 = ["ובכתבי", "הקדש", "אע\"פ", "ששניהם", "רוצים", "לא", "יחלוקו):"]) ∧
    (divide1549 s o true = false ↔ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

theorem consequence (s o a : Bool) :
    ((words.drop 0).take 8 = ["ליתני", "האי", "ולא", "ליתני", "האי", "סיפא", "אצטריכא", "ליה"] ∧
     (words.drop 10).take 5 = ["אע\"פ", "ששניהם", "רוצים", "לא", "יחלוקו):"]) ∧
    (divide1549 s o a ≠ a ↔ a = true ∧ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> cases a <;> decide

end Talmud.TheNeedForTheFinalClauseOnSacredScrolls

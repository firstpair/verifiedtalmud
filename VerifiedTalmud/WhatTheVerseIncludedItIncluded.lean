import VerifiedTalmud.Catalog
/-! 13b:5. The first flag says the verse included the animal for the rule, the second that the rule is the one named. What the verse included, it included; what it did not include, it did not. A rule applies only where the verse included it. -/
namespace Talmud.WhatTheVerseIncludedItIncluded
open Catalog

def words : List String := ["אמרי", "משום", "דרבי", "רחמנא", "דאית", "ביה", "תמורת", "שמו", "איגרועי", "איגרע", "אין", "דאמרינן", "מאי", "דרבי", "רבי", "ומאי", "דלא", "רבי", "לא", "רבי"]

abbrev ruleApplies (includedByVerse namedRule : Bool) : Bool := includedByVerse && namedRule

theorem textualCase  :
    ((words.drop 12).take 8 = ["מאי", "דרבי", "רבי", "ומאי", "דלא", "רבי", "לא", "רבי"]) ∧
    (ruleApplies true true = true ∧ ruleApplies false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 4).take 6 = ["דאית", "ביה", "תמורת", "שמו", "איגרועי", "איגרע"]) ∧
    (ruleApplies a b = false ↔ (a = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WhatTheVerseIncludedItIncluded

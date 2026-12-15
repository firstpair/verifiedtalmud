import VerifiedTalmud.Catalog
/-! 78a:1. True denotes inclusion of a hybrid. Begin with inclusion suggested by the first pair and exclusion by the last. This tests the symmetry of the competing arguments before any further interpretive rule. -/
namespace Talmud.CompetingDirectionsForOr
open Catalog

def words : List String := ["והא", "גבי", "קדשים", "נמי", "נאמר", "שור", "או", "כשב", "שאין", "אתה", "יכול", "להוציא", "כלאים", "מביניהם", "ונרבי", "מדסיפא", "למעט", "רישא", "נמי", "למעט", "אדרבה", "מדרישא", "לרבות", "סיפא", "נמי", "לרבות"]

abbrev harmonize (fromEnd first last : Bool) := if fromEnd then (last,last) else (first,first)

theorem textualCase  :
    ((words.drop 15).take 5 = ["מדסיפא", "למעט", "רישא", "נמי", "למעט"] ∧
     (words.drop 20).take 6 = ["אדרבה", "מדרישא", "לרבות", "סיפא", "נמי", "לרבות"]) ∧
    (harmonize true true false = (false,false) ∧ harmonize false true false = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 5).take 3 = ["שור", "או", "כשב"] ∧
     (words.drop 20).take 6 = ["אדרבה", "מדרישא", "לרבות", "סיפא", "נמי", "לרבות"]) ∧
    (harmonize true a b = harmonize false a b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CompetingDirectionsForOr

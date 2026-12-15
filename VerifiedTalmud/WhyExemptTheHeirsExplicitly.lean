import VerifiedTalmud.Catalog
/-! 47b:1. Assume heirs otherwise inherit their father’s obligation in this case. The verse exempts them. Use the argument from nonredundancy only for this case of partial admission. -/
namespace Talmud.WhyExemptTheHeirsExplicitly
open Catalog

def words : List String := ["אי", "אמרת", "בשלמא", "אביו", "כי", "האי", "גוונא", "מיחייב", "איצטריך", "קרא", "למיפטר", "גבי", "יורשין", "אלא", "אי", "אמרת", "אביו", "כי", "האי", "גוונא", "נמי", "פטור", "קרא", "גבי", "יורשין", "למה", "לי"]

abbrev withoutVerse (father : Bool) := father
abbrev withVerse (_father : Bool) := false

theorem textualCase (f : Bool) :
    ((words.drop 3).take 10 = ["אביו", "כי", "האי", "גוונא", "מיחייב", "איצטריך", "קרא", "למיפטר", "גבי", "יורשין"]) ∧
    (withoutVerse f ≠ withVerse f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 13).take 14 = ["אלא", "אי", "אמרת", "אביו", "כי", "האי", "גוונא", "נמי", "פטור", "קרא", "גבי", "יורשין", "למה", "לי"]) ∧
    (withoutVerse f ≠ withVerse f → withoutVerse f = true ∧ withVerse f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhyExemptTheHeirsExplicitly

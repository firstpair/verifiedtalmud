import VerifiedTalmud.Catalog
/-! 50a:12. Rava identifies the bull as the communal error offering. The last three words restrict the disputed qualifier to the goat. Track the bull and goat in order. Applying the qualifier to both would substitute the High Priest’s own bull while leaving the goat communal. -/
namespace Talmud.TheScopeOfTheYomKippurQualifier
open Catalog

def words : List String := ["אמר", "ליה", "מאי", "פר", "פר", "העלם", "דבר", "של", "צבור", "והא", "של", "יוה\"כ", "קתני", "כי", "קתני", "אדשעיר"]

abbrev communal338 (both : Bool) := (!both, true)
abbrev scope338 := words.drop 13

theorem textualCase  :
    ((words.drop 2).take 7 = ["מאי", "פר", "פר", "העלם", "דבר", "של", "צבור"] ∧
     (words.drop 13).take 3 = ["כי", "קתני", "אדשעיר"]) ∧
    (scope338 = ["כי","קתני","אדשעיר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 9).take 4 = ["והא", "של", "יוה\"כ", "קתני"] ∧
     (words.drop 13).take 3 = ["כי", "קתני", "אדשעיר"]) ∧
    (communal338 b = (true,true) ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheScopeOfTheYomKippurQualifier

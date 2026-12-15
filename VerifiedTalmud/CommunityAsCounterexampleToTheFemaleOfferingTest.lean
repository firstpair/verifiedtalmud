import VerifiedTalmud.Catalog
/-! 26a:29. Use the community as a counterexample within the two categories cited. Take the knowledge prerequisite for individual and community as premises. The separate question about the leader remains open. -/
namespace Talmud.CommunityAsCounterexampleToTheFemaleOfferingTest
open Catalog

def words : List String := ["ואי", "משום", "דיש", "בכל", "קרבנו", "נקבה", "צבור", "יוכיח", "דאין", "בקרבנן", "נקבה", "עד", "דאית", "להון", "ידיעה", "לא", "מחייב", "למה", "לי", "דכתיב", "ידיעה", "גבי", "נשיא"]

abbrev female (community : Bool) := !community
abbrev eligible (community knows otherConditions : Bool) := if community then otherConditions && knows else knows && otherConditions

theorem textualCase  :
    ((words.drop 6).take 5 = ["צבור", "יוכיח", "דאין", "בקרבנן", "נקבה"]) ∧
    (eligible true false true = false ∧ eligible true true true = true ∧ female true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c other : Bool) :
    ((words.drop 11).take 12 = ["עד", "דאית", "להון", "ידיעה", "לא", "מחייב", "למה", "לי", "דכתיב", "ידיעה", "גבי", "נשיא"]) ∧
    (eligible c false other = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases other <;> decide

end Talmud.CommunityAsCounterexampleToTheFemaleOfferingTest

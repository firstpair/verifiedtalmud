import VerifiedTalmud.Catalog
/-! 24a:9. The challenge contrasts the communal offering with the individual one in the case at issue. Both clauses together determine the two outcomes. Allow either individual outcome while retaining the communal premise. The inference relies on reading the communal qualification as a contrast. -/
namespace Talmud.TheIndividualInferenceFromTheCommunalException
open Catalog

def words : List String := ["תנן", "לפי", "שאין", "חטאת", "צבור", "מתה", "הא", "דיחיד", "מתה"]

abbrev compatible106 (communalDies individualDies : Bool) := !communalDies && individualDies
abbrev premise106 (communalDies individualDies : Bool) := compatible106 communalDies individualDies || compatible106 communalDies (!individualDies)

theorem textualCase (c i : Bool) :
    ((words.drop 1).take 5 = ["לפי", "שאין", "חטאת", "צבור", "מתה"] ∧
     (words.drop 6).take 3 = ["הא", "דיחיד", "מתה"]) ∧
    (compatible106 c i = true ↔ c = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

theorem consequence (i : Bool) :
    ((words.drop 2).take 4 = ["שאין", "חטאת", "צבור", "מתה"] ∧
     (words.drop 6).take 3 = ["הא", "דיחיד", "מתה"]) ∧
    (premise106 false i = true ∧ (compatible106 false i = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TheIndividualInferenceFromTheCommunalException

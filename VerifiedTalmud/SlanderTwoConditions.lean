import VerifiedTalmud.Catalog
/-! 46b:1. The flags record that the relations and the accusation each concern the ordinary manner. Failure of either condition suffices. -/
namespace Talmud.SlanderTwoConditions
open Catalog

def words : List String := ["אידי", "ואידי", "כדרכה", "בעינן", "אלא", "שלח", "רב", "כהנא", "משמיה", "דרבי", "יוחנן", "אינו", "חייב", "עד", "שיבעול", "כדרכה", "ויוציא", "שם", "רע", "בכדרכה:"]

abbrev liable (relations claim : Bool) := relations && claim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 1 = ["יוחנן"]) else
  false

theorem textualCase (r c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 9 = ["אינו", "חייב", "עד", "שיבעול", "כדרכה", "ויוציא", "שם", "רע", "בכדרכה:"]) ∧
    (liable r c = true ↔ r = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence (r c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["אידי", "ואידי", "כדרכה", "בעינן"]) ∧
    (liable r c = false ↔ r = false ∨ c = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.SlanderTwoConditions

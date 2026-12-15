import VerifiedTalmud.Catalog
/-! 106a:13. Jumping means volunteering the oath. The first case has an administered oath outside court. The two exceptions are disjoint from that class without exhausting all other possibilities. -/
namespace Talmud.TwoWaysOfFallingOutsideTheJudicialOath
open Catalog

def words : List String := ["הוא", "מותיב", "לה", "והוא", "מפרק", "לה", "לצדדין", "קתני", "השביע", "עליו", "חוץ", "לבית", "דין", "ובב\"ד", "קפץ"]

abbrev alternatives (court jumped : Bool) := (!court && !jumped) || (court && jumped)
abbrev regular (court jumped : Bool) := court && !jumped

theorem textualCase (c j : Bool) :
    ((words.drop 6).take 9 = ["לצדדין", "קתני", "השביע", "עליו", "חוץ", "לבית", "דין", "ובב\"ד", "קפץ"]) ∧
    (alternatives c j = true ↔ c = j) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases j <;> decide

theorem consequence (c j : Bool) :
    ((words.drop 8).take 7 = ["השביע", "עליו", "חוץ", "לבית", "דין", "ובב\"ד", "קפץ"]) ∧
    (alternatives c j = true → regular c j = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases j <;> decide

end Talmud.TwoWaysOfFallingOutsideTheJudicialOath

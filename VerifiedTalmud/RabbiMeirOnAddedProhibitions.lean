import VerifiedTalmud.Catalog
/-! 14b:1. The first flag says the view is Rabbi Meir’s, the second that the second prohibition adds or includes. For Rabbi Meir a prohibition does not take effect on another in general, so only such a prohibition applies. The first flag says the new prohibition adds people to it, the second that it includes more. Either suffices; with neither it does not take effect. -/
namespace Talmud.RabbiMeirOnAddedProhibitions
open Catalog

def words : List String := ["והא", "לית", "ליה", "לרבי", "מאיר", "איסור", "חל", "על", "איסור", "נהי", "דאיסור", "חל", "על", "איסור", "לית", "ליה", "איסור", "מוסיף", "ואיסור", "כולל", "אית", "ליה"]

abbrev applies (followsMeir additive : Bool) : Bool := !followsMeir || additive
abbrev takesEffect (adds includes : Bool) : Bool := adds || includes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["לרבי", "מאיר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 9 = ["והא", "לית", "ליה", "לרבי", "מאיר", "איסור", "חל", "על", "איסור"]) ∧
    (applies true a = a ∧ applies false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (i a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 6 = ["איסור", "מוסיף", "ואיסור", "כולל", "אית", "ליה"]) ∧
    (takesEffect false false = false ∧ takesEffect true i = true ∧ takesEffect a true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

end Talmud.RabbiMeirOnAddedProhibitions

import VerifiedTalmud.Catalog
/-! 120a:23. Compare eating and drinking in the absence of spoilage. Hold all other impurity conditions fixed. Use the answer’s premise that the liquid has spoiled. -/
namespace Talmud.DrinkingAndSpoilageInTheSun
open Catalog

def words : List String := ["אמר", "ריש", "לקיש", "אמר", "קרא", "(ויקרא", "ז,", "כה)", "נפש", "לרבות", "את", "השותה", "אי", "הכי", "בחמה", "נמי", "בחמה", "איסרוחי", "מסרח"]

abbrev expositor := «rabbi-shimon-b-lakish»
abbrev included (extendDrink drinking spoiled : Bool) := (!drinking || extendDrink) && !spoiled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 3 = ["אמר", "ריש", "לקיש"] ∧
     (words.drop 8).take 4 = ["נפש", "לרבות", "את", "השותה"]) ∧
    (expositor = «rabbi-shimon-b-lakish» ∧ (included true d false ≠ included false d false ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 14).take 5 = ["בחמה", "נמי", "בחמה", "איסרוחי", "מסרח"]) ∧
    (included e true true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DrinkingAndSpoilageInTheSun

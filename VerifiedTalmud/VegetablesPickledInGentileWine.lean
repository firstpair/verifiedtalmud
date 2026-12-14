import VerifiedTalmud.Catalog
/-! 38b:19. The flags mark that wine is known to have been added and that the dish is fish stew. Even where it is known, benefit from the vegetables is permitted. On Rabbi Meir’s view, benefit from fish stew with wine is prohibited; the Gemara asks what distinguishes the cases. -/
namespace Talmud.VegetablesPickledInGentileWine
open Catalog

def words : List String := ["ורבי", "יוחנן", "אמר", "אפילו", "בידוע", "נמי", "מותר", "ומאי", "שנא", "ממורייס", "לר\"מ", "דאסיר", "בהנאה"]

abbrev benefitAllowed (knownWine fishStew : Bool) : Bool := !knownWine || !fishStew

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  if p = «rabbi-meir» then decide ((words.drop 10).take 1 = ["לר\"מ"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 4 = ["אפילו", "בידוע", "נמי", "מותר"]) ∧
    (benefitAllowed true false = true ∧ benefitAllowed false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 3 = ["ומאי", "שנא", "ממורייס"]) ∧
    (benefitAllowed true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VegetablesPickledInGentileWine

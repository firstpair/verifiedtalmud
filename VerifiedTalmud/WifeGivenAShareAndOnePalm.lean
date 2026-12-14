import VerifiedTalmud.Catalog
/-! 133a:1–2. The numbers are the property left and the property the husband acquired later. If he had acquired property afterwards she would collect from it, so she collects now too. Plain Rav Kahana is left unnamed. The numbers are the palms left out of the division and the rest of the property; the flag selects Rav Yeimar’s view. Ravina thought she has only the one palm; Rav Yeimar: since she may collect from the palm, she collects from all the property. -/
namespace Talmud.WifeGivenAShareAndOnePalm
open Catalog

def paragraph1 : List String := ["אמר", "ליה", "רב", "כהנא", "אילו", "הדר", "קני", "מי", "לא", "שקלא", "וכיון", "דאילו", "הדר", "קני", "שקלא", "השתא", "נמי", "שקלא"]
def paragraph2 : List String := ["ההוא", "דפלגינהו", "לנכסיה", "לאתתיה", "ולבניה", "שייר", "חד", "דיקלא", "סבר", "רבינא", "למימר", "לית", "לה", "אלא", "חד", "דיקלא", "אמר", "ליה", "רב", "יימר", "לרבינא", "אי", "לית", "לה", "חד", "דיקלא", "נמי", "לית", "לה", "אלא", "מיגו", "דנחתא", "לדיקלא", "נחתא", "נמי", "לכולהו", "נכסי"]

def words : List String := paragraph1 ++ paragraph2
abbrev collects (otherProperty acquiredLater : Nat) : Bool := decide (otherProperty + acquiredLater > 0)
abbrev claim (palms rest : Nat) (yeimar : Bool) : Nat := if yeimar && decide (palms > 0) then palms + rest else palms

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 27).take 2 = ["רבינא", "למימר"]) else
  if p = «rav-yeimar» then decide ((words.drop 37).take 2 = ["יימר", "לרבינא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-yeimar» = true ∧
     (words.drop 4).take 6 = ["אילו", "הדר", "קני", "מי", "לא", "שקלא"]) ∧
    (collects 0 (n + 1) = true ∧ collects (n + 1) 0 = true) := by
  refine ⟨by decide, ?_⟩
  simp [collects]

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-yeimar» = true ∧
     (words.drop 48).take 7 = ["מיגו", "דנחתא", "לדיקלא", "נחתא", "נמי", "לכולהו", "נכסי"]) ∧
    (claim 1 10 false = 1 ∧ claim 1 10 true = 11 ∧ claim 0 10 true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WifeGivenAShareAndOnePalm

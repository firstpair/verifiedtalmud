import VerifiedTalmud.Catalog
/-! 11a:3–4. The meal offering of a sinner atones but is not disqualified by entering the Sanctuary. The first flag is that it atones; the second that it is a meal offering. Its status is uncertain: it is a dilemma raised by Rabbi Avin, catalogued as rabbi-avin-(ravin). -/
namespace Talmud.RabbiAvinsDilemmaOnTheBird
open Catalog

def paragraph3 : List String := ["מנחת", "חוטא", "תוכיח"]
def paragraph4 : List String := ["ולימא", "חטאת", "העוף", "תוכיח", "חטאת", "העוף", "בעיא", "דרבי", "אבין", "היא"]

def words : List String := paragraph3 ++ paragraph4
abbrev disqualifiedInside (atones isMealOffering : Bool) : Bool := atones && !isMealOffering
abbrev raisedBy : Person := «rabbi-avin-(ravin)»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 10).take 2 = ["דרבי", "אבין"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 0).take 3 = ["מנחת", "חוטא", "תוכיח"]) ∧
    (disqualifiedInside true true = false ∧ disqualifiedInside a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 7).take 6 = ["חטאת", "העוף", "בעיא", "דרבי", "אבין", "היא"]) ∧
    (raisedBy = «rabbi-avin-(ravin)» ∧ disqualifiedInside true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiAvinsDilemmaOnTheBird

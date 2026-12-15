import VerifiedTalmud.Catalog
/-! 35a:4–5. Take the listed animals as the initial examples. For others test both coverage by the general clause and resemblance to the examples. Compare the two tests on unnamed cases. Similarity is a parameter here. -/
namespace Talmud.DetailsAroundTheGeneralAnimalClause
open Catalog

def paragraph4 : List String := ["ורבי", "אלעזר", "דדריש", "מיעט", "וריבה", "פרט", "וכלל", "ופרט", "מנא", "ליה"]
def paragraph5 : List String := ["א\"ר", "אבהו", "נפקא", "ליה", "מהאי", "קרא", "(שמות", "כב,", "ט)", "וכי", "יתן", "איש", "אל", "רעהו", "חמור", "או", "שור", "או", "שה", "פרט", "וכל", "בהמה", "כלל", "לשמור", "חזר", "ופרט", "פרט", "וכלל", "ופרט", "אי", "אתה", "דן", "אלא", "כעין", "הפרט"]

def words : List String := paragraph4 ++ paragraph5
abbrev within (named inGeneral similar : Bool) := named || (inGeneral && similar)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 0).take 2 = ["ורבי", "אלעזר"]) else
  if p = «rabbi-abahu» then decide ((words.drop 10).take 2 = ["א\"ר", "אבהו"]) else
  false

theorem textualCase (g s : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 5).take 5 = ["פרט", "וכלל", "ופרט", "מנא", "ליה"] ∧
     (words.drop 24).take 12 = ["חמור", "או", "שור", "או", "שה", "פרט", "וכל", "בהמה", "כלל", "לשמור", "חזר", "ופרט"]) ∧
    (within false g s = true ↔ g = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence (g s : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 36).take 9 = ["פרט", "וכלל", "ופרט", "אי", "אתה", "דן", "אלא", "כעין", "הפרט"]) ∧
    (within false g s ≠ g ↔ g = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

end Talmud.DetailsAroundTheGeneralAnimalClause

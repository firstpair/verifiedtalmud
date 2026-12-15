import VerifiedTalmud.Catalog
/-! 25b:6–7. Yosef refers back to an earlier exchange. Compare only the explicit versions of Kahana and Rabba. No numbered Kahana is inferred. The first coordinate is the question and the second is the source of the answer. Rabba invokes the collection bowl. -/
namespace Talmud.TheBarrelQuestionAndTwoSourcesForItsAnswer
open Catalog

def paragraph6 : List String := ["רב", "יוסף", "מתני", "הכי", "רב", "כהנא", "מתני", "חבית", "בעא", "מיניה", "ופשט", "ליה", "חבית"]
def paragraph7 : List String := ["רבה", "מתני", "חבית", "בעא", "מיניה", "ופשט", "ליה", "מזרק", "אי", "אתה", "מודה", "במזרק", "שאי", "איפשר", "לו", "בלא", "זינוק"]

def words : List String := paragraph6 ++ paragraph7
inductive Vessel where | barrel | bowl deriving DecidableEq
abbrev exchange (rabba : Bool) := (Vessel.barrel, if rabba then Vessel.bowl else Vessel.barrel)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 2 = ["רב", "יוסף"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 13).take 2 = ["רבה", "מתני"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 10 = ["רב", "יוסף", "מתני", "הכי", "רב", "כהנא", "מתני", "חבית", "בעא", "מיניה"] ∧
     (words.drop 13).take 5 = ["רבה", "מתני", "חבית", "בעא", "מיניה"]) ∧
    ((exchange r).1 = .barrel) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 10).take 3 = ["ופשט", "ליה", "חבית"] ∧
     (words.drop 18).take 3 = ["ופשט", "ליה", "מזרק"]) ∧
    ((exchange r).1 ≠ (exchange r).2 ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheBarrelQuestionAndTwoSourcesForItsAnswer

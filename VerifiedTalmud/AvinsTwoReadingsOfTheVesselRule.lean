import VerifiedTalmud.Catalog
/-! 92b:15–16. Avin poses alternatives. Under the first, use of a vessel does not itself disqualify the bird offering in the stated case. Under the second reading the vessel is excluded. The disagreement affects the collected case and remains a question here. -/
namespace Talmud.AvinsTwoReadingsOfTheVesselRule
open Catalog

def paragraph15 : List String := ["בעי", "רבי", "אבין", "נשפך", "על", "הרצפה", "ואספה", "מהו"]
def paragraph16 : List String := ["אצרוכיה", "הוא", "דלא", "אצרכיה", "רחמנא", "כלי", "שרת", "והלכך", "אוספו", "וכשר", "או", "דלמא", "מיפסל", "פסל", "ביה", "רחמנא", "כלי", "שרת", "והלכך", "אוספו", "ופסול"]

def words : List String := paragraph15 ++ paragraph16
abbrev vessel122 (excluded used : Bool) := !(excluded && used)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 1).take 2 = ["רבי", "אבין"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 0).take 3 = ["בעי", "רבי", "אבין"] ∧
     (words.drop 8).take 10 = ["אצרוכיה", "הוא", "דלא", "אצרכיה", "רחמנא", "כלי", "שרת", "והלכך", "אוספו", "וכשר"]) ∧
    (vessel122 false u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 18).take 11 = ["או", "דלמא", "מיפסל", "פסל", "ביה", "רחמנא", "כלי", "שרת", "והלכך", "אוספו", "ופסול"]) ∧
    (vessel122 true u ≠ vessel122 false u ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.AvinsTwoReadingsOfTheVesselRule

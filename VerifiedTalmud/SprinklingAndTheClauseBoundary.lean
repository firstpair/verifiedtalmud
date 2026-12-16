import VerifiedTalmud.Catalog
/-! 25a:17. The Rabbis derive sprinkling from immersion because both effect purification. He treats washing clothes as a break in the passage. The flag records whether that division controls the comparison. -/
namespace Talmud.SprinklingAndTheClauseBoundary
open Catalog

def words : List String := ["ורבנן", "נמי", "נדמייה", "לטומאה", "טהרה", "מטהרה", "הוה", "ליה", "למילף", "ורבי", "נדמייה", "לטבילה", "וכבס", "בגדיו", "הפסיק", "הענין"]

abbrev analogy160 (boundary : Bool) := if boundary then "impurity" else "immersion"

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 1 = ["ורבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 5 = ["טהרה", "מטהרה", "הוה", "ליה", "למילף"]) ∧
    (analogy160 false = "immersion") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 9).take 3 = ["ורבי", "נדמייה", "לטבילה"] ∧
     (words.drop 12).take 4 = ["וכבס", "בגדיו", "הפסיק", "הענין"]) ∧
    (analogy160 b = "impurity" ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SprinklingAndTheClauseBoundary

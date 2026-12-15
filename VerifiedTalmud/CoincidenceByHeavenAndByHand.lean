import VerifiedTalmud.Catalog
/-! 18a:1. Treat precision as possible coincidence. Model the a fortiori step as a conditional premise. A countermodel tests the direction of inference alone, independently of the sage’s affirmative premise. -/
namespace Talmud.CoincidenceByHeavenAndByHand
open Catalog

def words : List String := ["סבר", "לה", "כרבי", "יוסי", "הגלילי", "דאמר", "אפשר", "לצמצם", "בידי", "שמים", "וכל", "שכן", "בידי", "אדם"]

abbrev inference (natural human : Bool) := natural = true → human = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 2).take 3 = ["כרבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 6).take 8 = ["אפשר", "לצמצם", "בידי", "שמים", "וכל", "שכן", "בידי", "אדם"]) ∧
    (inference true h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 10).take 4 = ["וכל", "שכן", "בידי", "אדם"]) ∧
    (inference false true ∧ ¬ inference true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CoincidenceByHeavenAndByHand

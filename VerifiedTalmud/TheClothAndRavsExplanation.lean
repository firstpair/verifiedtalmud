import VerifiedTalmud.Catalog
import VerifiedTalmud.EatingWithACloth
/-! 107b:1. Check Shmuel’s observation at 107a:14. Model two possible reasons for the cloth, a proposed substitute or Rav’s stated delicacy after washing. Both can explain the observation. Restrict the possibilities to the two motives above. Rav’s answer defeats the inference that a cloth substituted for washing. -/
namespace Talmud.TheClothAndRavsExplanation
open Catalog

def words : List String := ["עבדין", "כדין", "אמר", "ליה", "דעתי", "קצרה", "עלי"]

abbrev cloth1637 (washed delicate : Bool) := !washed || delicate
abbrev incident1637 := Talmud.EatingWithACloth.paragraph14
def inPassage (p : Person) : Bool := [«shmuel-(amora)»,«rav»].contains p

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["עבדין", "כדין", "אמר", "ליה", "דעתי", "קצרה", "עלי"]) ∧
    (incident1637.drop 3 = ["אשכחיה","לרב","דקאכיל","במפה","אמר","ליה"] ∧ cloth1637 false false = cloth1637 true true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 5 = ["אמר", "ליה", "דעתי", "קצרה", "עלי"]) ∧
    (cloth1637 false d ≠ cloth1637 true d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheClothAndRavsExplanation

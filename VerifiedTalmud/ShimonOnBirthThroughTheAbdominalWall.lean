import VerifiedTalmud.Catalog
/-! 40a:1. For the stated birth the triple represents the impurity period, purity period and offering, in that order. These are the ritual categories of the mishna. He applies the ordinary birth classification. All three consequences therefore change together in this comparison. -/
namespace Talmud.ShimonOnBirthThroughTheAbdominalWall
open Catalog

def words : List String := ["מתני׳", "יוצא", "דופן", "אין", "יושבין", "עליו", "ימי", "טומאה", "וימי", "טהרה", "ואין", "חייבין", "עליו", "קרבן", "ר\"ש", "אומר", "הרי", "זה", "כילוד"]

abbrev birthRules (shimon : Bool) := (shimon,shimon,shimon)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 14).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 11 = ["אין", "יושבין", "עליו", "ימי", "טומאה", "וימי", "טהרה", "ואין", "חייבין", "עליו", "קרבן"]) ∧
    (birthRules false = (false,false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 5 = ["ר\"ש", "אומר", "הרי", "זה", "כילוד"]) ∧
    (birthRules true = (true,true,true) ∧ birthRules true ≠ birthRules false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShimonOnBirthThroughTheAbdominalWall

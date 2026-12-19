import VerifiedTalmud.Catalog
/-! 15b:1. The flag says whose view; valid. Invalid. -/
namespace Talmud.PotOfAnimalHorn
open Catalog

def words : List String := ["ור'", "מאיר", "מטהר", "וכותבין", "עליו", "גיטי", "נשים", "ור'", "יוסי", "הגלילי", "פוסל:"]

abbrev valid3928 (meir : Bool) : Bool := meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 2 = ["ור'", "מאיר"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 7).take 3 = ["ור'", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 7 = ["ור'", "מאיר", "מטהר", "וכותבין", "עליו", "גיטי", "נשים"]) ∧
    (valid3928 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 7).take 4 = ["ור'", "יוסי", "הגלילי", "פוסל:"]) ∧
    (valid3928 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PotOfAnimalHorn

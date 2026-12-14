import VerifiedTalmud.Catalog
/-! 6a:10–11. The first flag records whether the established right was for beams; the second is true for the view that a right for rafters extends to beams. In this version either right carries the other. -/
namespace Talmud.RaftersAndBeams
open Catalog

def paragraph10 : List String := ["אמר", "ר\"נ", "אחזיק", "להורדי", "לא", "אחזיק", "לכשורי", "לכשורי", "אחזיק", "להורדי", "רב", "יוסף", "אמר", "אחזיק", "להורדי", "אחזיק", "לכשורי"]
def paragraph11 : List String := ["איכא", "דאמרי", "אמר", "רב", "נחמן", "אחזיק", "להורדי", "אחזיק", "לכשורי", "לכשורי", "אחזיק", "להורדי"]

def words : List String := paragraph10 ++ paragraph11
abbrev carries (establishedBeams generous : Bool) := establishedBeams || generous

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 19).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 10).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 7 = ["רב", "יוסף", "אמר", "אחזיק", "להורדי", "אחזיק", "לכשורי"]) ∧
    (carries false false = false ∧ carries true false = true ∧ carries false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 22).take 7 = ["אחזיק", "להורדי", "אחזיק", "לכשורי", "לכשורי", "אחזיק", "להורדי"]) ∧
    (carries b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RaftersAndBeams

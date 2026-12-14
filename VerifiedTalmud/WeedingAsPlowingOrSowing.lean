import VerifiedTalmud.Catalog
/-! 2b:3. Rabba: plowing; Rav Yosef: sowing. Both weeding and watering aid growth; the flags mark weeding and watering. -/
namespace Talmud.WeedingAsPlowingOrSowing
open Catalog

def words : List String := ["אתמר", "המנכש", "והמשקה", "מים", "לזרעים", "בשבת", "משום", "מאי", "מתרינן", "ביה", "רבה", "אמר", "משום", "חורש", "רב", "יוסף", "אמר", "משום", "זורע"]

abbrev category (rabbaView : Bool) : String := if rabbaView then "plowing" else "sowing"
abbrev aidsGrowth (weeding watering : Bool) := weeding || watering

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 10).take 3 = ["רבה", "אמר", "משום"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 15).take 3 = ["יוסף", "אמר", "משום"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 4 = ["רבה", "אמר", "משום", "חורש"]) ∧
    (category true = "plowing" ∧ category false = "sowing") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 1).take 4 = ["המנכש", "והמשקה", "מים", "לזרעים"]) ∧
    (aidsGrowth w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WeedingAsPlowingOrSowing

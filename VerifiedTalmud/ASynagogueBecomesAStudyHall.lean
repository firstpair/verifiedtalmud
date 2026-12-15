import VerifiedTalmud.Catalog
/-! 27a:1. Separate Rav Pappi’s position from the authority cited in its support. Read the abbreviation as synagogue and retain the order of source and destination. The reverse direction is outside the cited sentence. -/
namespace Talmud.ASynagogueBecomesAStudyHall
open Catalog

def words : List String := ["כוותיה", "דרב", "פפי", "מסתברא", "דא\"ר", "יהושע", "בן", "לוי", "בהכ\"נ", "מותר", "לעשותו", "בית", "המדרש", "ש\"מ"]

abbrev conversion := (words.drop 8).take 5
abbrev endorsement := words.take 4

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 1).take 2 = ["דרב", "פפי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 4).take 4 = ["דא\"ר", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 4 = ["כוותיה", "דרב", "פפי", "מסתברא"] ∧
     (words.drop 4).take 4 = ["דא\"ר", "יהושע", "בן", "לוי"]) ∧
    (endorsement = ["כוותיה","דרב","פפי","מסתברא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 8).take 6 = ["בהכ\"נ", "מותר", "לעשותו", "בית", "המדרש", "ש\"מ"]) ∧
    (conversion = ["בהכ\"נ","מותר","לעשותו","בית","המדרש"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ASynagogueBecomesAStudyHall

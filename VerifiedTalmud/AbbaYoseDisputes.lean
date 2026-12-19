import VerifiedTalmud.Catalog
/-! 52a:19. Said. Abba Yose and Rabbis. -/
namespace Talmud.AbbaYoseDisputes
open Catalog

def words : List String := ["א\"ר", "יוחנן", "פליגי", "בה", "אבא", "יוסי", "בן", "דוסתאי", "ורבנן"]

abbrev disputes4735 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «abba-yose-b-dostai» then decide ((words.drop 4).take 4 = ["אבא", "יוסי", "בן", "דוסתאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «abba-yose-b-dostai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 2 = ["א\"ר", "יוחנן"]) ∧
    (disputes4735 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abba-yose-b-dostai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 7 = ["פליגי", "בה", "אבא", "יוסי", "בן", "דוסתאי", "ורבנן"]) ∧
    (disputes4735 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbaYoseDisputes

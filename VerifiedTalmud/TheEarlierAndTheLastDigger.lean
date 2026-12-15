import VerifiedTalmud.Catalog
/-! 51b:1. Use the aligned proposal assigning all diggers to Rabbi Yehuda HaNasi’s view and only the last to the Rabbis. True marks the last participant. Keep the attribution tentative, as the paragraph asks a question. -/
namespace Talmud.TheEarlierAndTheLastDigger
open Catalog

def words : List String := ["לימא", "הא", "רבי", "הא", "רבנן"]

abbrev liable (allDiggers last : Bool) := allDiggers || last

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 1 = ["רבי"]) else
  false

theorem textualCase (last : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["לימא", "הא", "רבי", "הא", "רבנן"]) ∧
    (liable true last ≠ liable false last ↔ last = false) := by
  refine ⟨by decide, ?_⟩
  cases last <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 4 = ["הא", "רבי", "הא", "רבנן"]) ∧
    (liable a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheEarlierAndTheLastDigger

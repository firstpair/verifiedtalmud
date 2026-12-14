import VerifiedTalmud.Catalog
/-! 66a:11. A true flag is wine falling into vinegar and a false flag the reverse. A false value means the measure is imparting taste. Both agree when vinegar falls into wine. -/
namespace Talmud.WineIntoVinegar
open Catalog

def words : List String := ["חלא", "לגו", "חמרא", "דברי", "הכל", "בנותן", "טעם", "חמרא", "לגו", "חלא", "אביי", "אמר", "במשהו", "ורבא", "אמר", "בנותן", "טעם"]

abbrev abayeAnyAmount (wineIntoVinegar : Bool) := wineIntoVinegar
abbrev ravaAnyAmount (_wineIntoVinegar : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 13).take 1 = ["ורבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["חלא", "לגו", "חמרא", "דברי", "הכל", "בנותן", "טעם"]) ∧
    (abayeAnyAmount w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 10 = ["חמרא", "לגו", "חלא", "אביי", "אמר", "במשהו", "ורבא", "אמר", "בנותן", "טעם"]) ∧
    (abayeAnyAmount w ≠ ravaAnyAmount w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WineIntoVinegar

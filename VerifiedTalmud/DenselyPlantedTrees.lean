import VerifiedTalmud.Catalog
/-! 37b:5. The first flag says the trees are densely planted, the second selects Rava’s version. On the Neharde’a version eating their produce gives no presumption of ownership. Rava objects from a field of alfalfa, which is acquired by eating it, and restates the rule: one who sells densely planted trees sells no land with them. -/
namespace Talmud.DenselyPlantedTrees
open Catalog

def words : List String := ["אמרי", "נהרדעי", "אכלן", "רצופין", "אין", "לו", "חזקה", "מתקיף", "לה", "רבא", "אלא", "מעתה", "האי", "מישרא", "דאספסתא", "במאי", "קני", "לה", "אלא", "אמר", "רבא", "מכרן", "רצופין", "אין", "לו", "קרקע"]

abbrev hasPresumption (dense ravaVersion : Bool) : Bool := ravaVersion || !dense
abbrev landWithSale (dense ravaVersion : Bool) : Bool := !(dense && ravaVersion)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 3 = ["מתקיף", "לה", "רבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["אכלן", "רצופין", "אין", "לו", "חזקה"]) ∧
    (hasPresumption true false = false ∧ hasPresumption false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 21).take 5 = ["מכרן", "רצופין", "אין", "לו", "קרקע"]) ∧
    (landWithSale true true = false ∧ landWithSale false true = true ∧ hasPresumption true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DenselyPlantedTrees

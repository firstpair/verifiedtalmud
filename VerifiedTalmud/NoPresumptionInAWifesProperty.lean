import VerifiedTalmud.Catalog
/-! 50b:10. The flags mark that the property belongs to a married woman and that it was held three years. Rav: no presumption of ownership is established in it. Same flags. Only in property that is not a married woman’s, after three years. -/
namespace Talmud.NoPresumptionInAWifesProperty
open Catalog

def words : List String := ["גופא", "אמר", "רב", "אין", "מחזיקין", "בנכסי", "אשת", "איש"]

abbrev establishes (wifesProperty threeYears : Bool) : Bool := !wifesProperty && threeYears

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["רב"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 3).take 5 = ["אין", "מחזיקין", "בנכסי", "אשת", "איש"]) ∧
    (establishes true y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 3 = ["גופא", "אמר", "רב"]) ∧
    (establishes w true = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.NoPresumptionInAWifesProperty

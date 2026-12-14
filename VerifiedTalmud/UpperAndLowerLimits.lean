import VerifiedTalmud.Catalog
/-! 44a:7. A true flag selects the upper limit. The model records only the attribution chains. The second answer adds Rabba bar Avuh to the chain. -/
namespace Talmud.UpperAndLowerLimits
open Catalog

def words : List String := ["למעלה", "עד", "כמה", "אמר", "רב", "נחמן", "עד", "כדי", "תפיסת", "יד", "למטה", "עד", "כמה", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "עד", "כדי", "שישעיר"]

abbrev source (upper : Bool) : Option Person := if upper then none else some «rabbah-b-avuha»

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 5).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 17).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 0).take 10 = ["למעלה", "עד", "כמה", "אמר", "רב", "נחמן", "עד", "כדי", "תפיסת", "יד"]) ∧
    (source true = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 10).take 13 = ["למטה", "עד", "כמה", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "עד", "כדי", "שישעיר"]) ∧
    (source false = some «rabbah-b-avuha» ∧ source true ≠ source false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UpperAndLowerLimits

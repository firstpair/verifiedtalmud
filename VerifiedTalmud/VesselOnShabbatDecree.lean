import VerifiedTalmud.Catalog
/-! 17b:16. Not. A decree. -/
namespace Talmud.VesselOnShabbatDecree
open Catalog

def words : List String := ["גמ׳", "דכולי", "עלמא", "מיהת", "כלי", "בשבת", "לא", "מאי", "טעמא", "אמר", "רבה", "גזרה"]

abbrev decree4182 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 9).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 1).take 6 = ["דכולי", "עלמא", "מיהת", "כלי", "בשבת", "לא"]) ∧
    (decree4182 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 5 = ["מאי", "טעמא", "אמר", "רבה", "גזרה"]) ∧
    (decree4182 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselOnShabbatDecree

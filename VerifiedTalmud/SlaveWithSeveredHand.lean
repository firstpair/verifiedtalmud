import VerifiedTalmud.Catalog
/-! 100b:7. Here it is. Slave with severed hand. -/
namespace Talmud.SlaveWithSeveredHand
open Catalog

def words : List String := ["אכתי", "הילך", "הוא", "אמר", "רבא", "עבדא", "דקטע", "לידיה", "ושדה", "שחפר", "בה", "בורות", "שיחין", "ומערות"]

abbrev stillHere4591 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אכתי", "הילך", "הוא"]) ∧
    (stillHere4591 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 5).take 3 = ["עבדא", "דקטע", "לידיה"]) ∧
    (stillHere4591 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaveWithSeveredHand

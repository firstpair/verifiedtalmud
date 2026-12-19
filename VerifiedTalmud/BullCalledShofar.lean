import VerifiedTalmud.Catalog
/-! 26a:5. A cow is also called shofar. Shor is par from shofar. -/
namespace Talmud.BullCalledShofar
open Catalog

def words : List String := ["ור'", "יוסי", "אמר", "לך", "דפרה", "נמי", "אקרי", "שופר", "דכתיב", "(תהלים", "סט,", "לב)", "ותיטב", "לה'", "משור", "פר", "אם", "שור", "למה", "פר", "ואם", "פר", "למה", "שור", "אלא", "מאי", "שור", "פר", "משופר"]

abbrev shofar3706 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 2 = ["ור'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 8 = ["ור'", "יוסי", "אמר", "לך", "דפרה", "נמי", "אקרי", "שופר"]) ∧
    (shofar3706 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 24).take 5 = ["אלא", "מאי", "שור", "פר", "משופר"]) ∧
    (shofar3706 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BullCalledShofar

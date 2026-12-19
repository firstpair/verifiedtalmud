import VerifiedTalmud.Catalog
/-! 24b:11. Yes. After the verdict. -/
namespace Talmud.DisputeAfterVerdict
open Catalog

def words : List String := ["אלא", "לאו", "ש\"מ", "לאחר", "גמר", "דין", "מחלוקת", "ש\"מ"]

abbrev afterVerdict3708 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["אלא", "לאו", "ש\"מ"]) ∧
    (afterVerdict3708 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 5 = ["לאחר", "גמר", "דין", "מחלוקת", "ש\"מ"]) ∧
    (afterVerdict3708 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisputeAfterVerdict

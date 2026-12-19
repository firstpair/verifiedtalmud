import VerifiedTalmud.Catalog
/-! 105b:1. Asked. The flag says whether hand recoils. -/
namespace Talmud.HandRecoilsNoWashing
open Catalog

def words : List String := ["סולדת", "בהן", "אבל", "היד", "סולדת", "בהן", "אין", "נוטלין", "בהן"]

abbrev wash4663 (recoils : Bool) : Bool := !recoils

theorem textualCase  :
    ((words.drop 0).take 2 = ["סולדת", "בהן"]) ∧
    (wash4663 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 7 = ["אבל", "היד", "סולדת", "בהן", "אין", "נוטלין", "בהן"]) ∧
    (wash4663 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandRecoilsNoWashing

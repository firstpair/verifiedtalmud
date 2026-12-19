import VerifiedTalmud.Catalog
/-! 10b:28. Redeem. Obvious. -/
namespace Talmud.RedeemAnyAmount
open Catalog

def words : List String := ["אמר", "מר", "תפדה", "תפדה", "[תפדה]", "מיד", "תפדה", "כל", "שהוא", "פשיטא"]

abbrev anyAmount3593 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["אמר", "מר", "תפדה", "תפדה"]) ∧
    (anyAmount3593 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["מיד", "תפדה", "כל", "שהוא", "פשיטא"]) ∧
    (anyAmount3593 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedeemAnyAmount

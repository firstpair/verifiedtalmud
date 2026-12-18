import VerifiedTalmud.Catalog
/-! 97a:1. The flag says whether it is taken as a gift. No. -/
namespace Talmud.GiftDoesNotEnhance
open Catalog

def words : List String := ["אם", "במתנה", "נוטלן", "לא", "כך", "יפה", "כחו"]

abbrev seizes3252 (gift : Bool) : Bool := !gift

theorem textualCase  :
    ((words.drop 0).take 3 = ["אם", "במתנה", "נוטלן"]) ∧
    (seizes3252 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["לא", "כך", "יפה", "כחו"]) ∧
    (seizes3252 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiftDoesNotEnhance

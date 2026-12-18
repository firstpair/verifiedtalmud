import VerifiedTalmud.Catalog
/-! 30a:1. The flag says whether he joins himself to the congregation. “Lead us”, in the plural. -/
namespace Talmud.PrayInThePlural
open Catalog

def words : List String := ["לישתף", "איניש", "נפשיה", "בהדי", "צבורא", "היכי", "נימא", "יהי", "רצון", "מלפניך", "ה'", "אלהינו", "שתוליכנו", "לשלום", "וכו'"]

abbrev plural2499 (withCongregation : Bool) : Bool := withCongregation

theorem textualCase  :
    ((words.drop 0).take 5 = ["לישתף", "איניש", "נפשיה", "בהדי", "צבורא"]) ∧
    (plural2499 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 2 = ["שתוליכנו", "לשלום"]) ∧
    (plural2499 true = true ∧ plural2499 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrayInThePlural

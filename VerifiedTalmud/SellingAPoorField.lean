import VerifiedTalmud.Catalog
/-! 168a:6. The flag says whether he sells a poor field. A field sold for its poor quality. -/
namespace Talmud.SellingAPoorField
open Catalog

def words : List String := ["כותבין", "שטר", "למוכר", "אף", "על", "פי", "שאין", "לוקח", "וכו':", "פשיטא", "לא", "צריכא", "במוכר", "שדהו", "מפני", "רעתה:"]

abbrev buyerPays3316 (badField : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["כותבין", "שטר", "למוכר", "אף", "על", "פי", "שאין", "לוקח"]) ∧
    (buyerPays3316 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["לא", "צריכא", "במוכר", "שדהו", "מפני", "רעתה:"]) ∧
    (buyerPays3316 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SellingAPoorField

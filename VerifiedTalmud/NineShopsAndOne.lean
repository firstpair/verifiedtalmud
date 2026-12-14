import VerifiedTalmud.Catalog
/-! 18a:10–11. Nine shops sell slaughtered meat and one sells carcass meat; meat bought from an unknown shop is a fixed doubt and forbidden although most shops are kosher. For meat found outside the shops one follows the majority: with nine of ten shops kosher it is permitted, with an even split it is not. -/
namespace Talmud.NineShopsAndOne
open Catalog

def paragraph10 : List String := ["דתניא", "תשע", "חנויות", "כולן", "מוכרות", "בשר", "שחוטה", "ואחת", "מוכרת", "בשר", "נבלה", "ולקח", "מאחת", "מהן", "ואינו", "יודע", "מאיזה", "מהן", "לקח", "ספקו", "אסור"]
def paragraph11 : List String := ["ובנמצא", "הלך", "אחר", "הרוב"]

def words : List String := paragraph10 ++ paragraph11
abbrev permitted (found : Bool) (kosherShops shops : Nat) : Bool := found && decide (shops < 2 * kosherShops)

theorem textualCase  :
    ((words.drop 1).take 10 = ["תשע", "חנויות", "כולן", "מוכרות", "בשר", "שחוטה", "ואחת", "מוכרת", "בשר", "נבלה"]) ∧
    (permitted false 9 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 4 = ["ובנמצא", "הלך", "אחר", "הרוב"]) ∧
    (permitted true 9 10 = true ∧ permitted true 5 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineShopsAndOne

import VerifiedTalmud.Catalog
/-! 140b:15. Assume the mother is not seated and all other conditions for sending her away hold. Compare the baraita’s reading of resting with the proposed narrower wording. -/
namespace Talmud.WingsTouchingTheNest
open Catalog

def words : List String := ["גמ׳", "תנו", "רבנן", "רובצת", "ולא", "מעופפת", "יכול", "אפי'", "כנפיה", "נוגעות", "בקן", "ת\"ל", "רובצת", "מאי", "תלמודא", "מדלא", "כתיב", "יושבת"]

abbrev resting (sitting wingsTouch : Bool) := sitting || wingsTouch

theorem textualCase (w : Bool) :
    ((words.drop 3).take 3 = ["רובצת", "ולא", "מעופפת"] ∧
     (words.drop 8).take 5 = ["כנפיה", "נוגעות", "בקן", "ת\"ל", "רובצת"]) ∧
    (resting false w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s w : Bool) :
    ((words.drop 13).take 5 = ["מאי", "תלמודא", "מדלא", "כתיב", "יושבת"]) ∧
    (resting s w ≠ s ↔ s = false ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.WingsTouchingTheNest

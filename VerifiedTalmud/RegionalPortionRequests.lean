import VerifiedTalmud.Catalog
/-! 29a:1. Sura and Neresh name the same portion differently. Count in units small enough that the full portion is even. Use eight equal units per whole. Neither request specifies a price. -/
namespace Talmud.RegionalPortionRequests
open Catalog

def words : List String := ["דבסורא", "אמרי", "תרטא", "ופלגו", "תרטא", "בנרש", "אמרי", "חלקא", "ופלגו", "חלקא", "בפומבדיתא", "אמרי", "אוזיא", "ופלגו", "אוזיא", "בנהר", "פקוד", "ובמתא", "מחסיא", "אמרי", "רבעא", "ופלגו", "רבעא:"]

abbrev request531 (unit : Nat) (half : Bool) := if half then unit / 2 else unit

theorem textualCase (n : Nat) :
    ((words.drop 0).take 5 = ["דבסורא", "אמרי", "תרטא", "ופלגו", "תרטא"] ∧
     (words.drop 5).take 5 = ["בנרש", "אמרי", "חלקא", "ופלגו", "חלקא"]) ∧
    (request531 (2*n) true + request531 (2*n) true = request531 (2*n) false) := by
  refine ⟨by decide, ?_⟩
  simp [request531] <;> omega

theorem consequence (n : Nat) :
    ((words.drop 15).take 8 = ["בנהר", "פקוד", "ובמתא", "מחסיא", "אמרי", "רבעא", "ופלגו", "רבעא:"]) ∧
    (8 * request531 (2*n) true = 8*n) := by
  refine ⟨by decide, ?_⟩
  simp [request531] <;> omega

end Talmud.RegionalPortionRequests

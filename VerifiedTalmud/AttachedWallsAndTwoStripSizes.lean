import VerifiedTalmud.Catalog
/-! 7a:6. Compare adjacent walls with opposite walls. Narrow means the expansive handbreadth and wide means the larger qualifying strip. Assume correct placement. Restrict the dimensions to the two alternatives given in the explanation. -/
namespace Talmud.AttachedWallsAndTwoStripSizes
open Catalog

def words : List String := ["ומאי", "שנא", "התם", "דקאמרת", "סגיא", "טפח", "שוחק", "ומאי", "שנא", "הכא", "דקאמרת", "בעיא", "פס", "ארבעה", "התם", "דאיכא", "שתי", "דפנות", "כהלכתן", "סגי", "ליה", "בטפח", "שוחק", "הכא", "דליכא", "שתי", "דפנות", "אי", "איכא", "פס", "ארבעה", "אין", "אי", "לא", "לא"]

abbrev adequate (joined wide : Bool) := joined || wide

theorem textualCase (w : Bool) :
    ((words.drop 14).take 9 = ["התם", "דאיכא", "שתי", "דפנות", "כהלכתן", "סגי", "ליה", "בטפח", "שוחק"] ∧
     (words.drop 23).take 12 = ["הכא", "דליכא", "שתי", "דפנות", "אי", "איכא", "פס", "ארבעה", "אין", "אי", "לא", "לא"]) ∧
    (adequate true w ≠ adequate false w ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (j : Bool) :
    ((words.drop 4).take 3 = ["סגיא", "טפח", "שוחק"] ∧
     (words.drop 11).take 3 = ["בעיא", "פס", "ארבעה"]) ∧
    (adequate j true ≠ adequate j false ↔ j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.AttachedWallsAndTwoStripSizes

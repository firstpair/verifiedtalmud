import VerifiedTalmud.Catalog
/-! 11b:1. The first flag marks one who fasts, the second that he can bear the distress without harm. The verse is read as though something sacred is lodged in one’s body, which one may not harm. The flags are as before. One who can bear the distress is called holy; one who cannot, and fasts anyway, is called a sinner. -/
namespace Talmud.FasterWhoCanBearIt
open Catalog

def words : List String := ["כאילו", "קדוש", "שרוי", "בתוך", "מעיו", "שנאמר", "(הושע", "יא,", "ט)", "בקרבך", "קדוש", "ולא", "אבוא", "בעיר", "לא", "קשיא", "הא", "דמצי", "לצעורי", "נפשיה", "הא", "דלא", "מצי", "לצעורי", "נפשיה"]

abbrev holy (fasts canBear : Bool) : Bool := fasts && canBear
abbrev sinner (fasts canBear : Bool) : Bool := fasts && !canBear

theorem textualCase (f : Bool) :
    ((words.drop 0).take 5 = ["כאילו", "קדוש", "שרוי", "בתוך", "מעיו"]) ∧
    (sinner true false = true ∧ sinner f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    ((words.drop 16).take 9 = ["הא", "דמצי", "לצעורי", "נפשיה", "הא", "דלא", "מצי", "לצעורי", "נפשיה"]) ∧
    (holy true c = c ∧ sinner true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FasterWhoCanBearIt

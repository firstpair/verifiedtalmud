import VerifiedTalmud.Catalog
/-! 114a:3. The flag says whether it is a Jewish child. We tell him to stop. -/
namespace Talmud.GentileOrChildExtinguishing
open Catalog

def words : List String := ["ת\"ש", "עובד", "כוכבים", "שבא", "לכבות", "אין", "אומרים", "לו", "כבה", "ואל", "תכבה", "מפני", "שאין", "שביתתו", "עליהם", "קטן", "הבא", "לכבות", "אומרים", "לו", "אל", "תכבה", "ששביתתו", "עליהם"]

abbrev mustStop3191 (jewishChild : Bool) : Bool := jewishChild

theorem textualCase  :
    ((words.drop 1).take 10 = ["עובד", "כוכבים", "שבא", "לכבות", "אין", "אומרים", "לו", "כבה", "ואל", "תכבה"]) ∧
    (mustStop3191 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 9 = ["קטן", "הבא", "לכבות", "אומרים", "לו", "אל", "תכבה", "ששביתתו", "עליהם"]) ∧
    (mustStop3191 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileOrChildExtinguishing

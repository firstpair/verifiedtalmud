import VerifiedTalmud.Catalog
/-! 95b:2. Borrowed. Exempt. -/
namespace Talmud.BorrowedWithOwner
open Catalog

def words : List String := ["ת\"ש", "שאלה", "ושאל", "בעליה", "עמה", "שכרה", "ושכר", "בעליה", "עמה", "שאלה", "ושכר", "בעליה", "עמה", "שכרה", "ושאל", "בעליה", "עמה", "אף", "על", "פי", "שהבעלים", "עושין", "מלאכה", "במקום", "אחר", "ומתה", "פטור"]

abbrev exempt5241 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["שאלה", "ושאל", "בעליה", "עמה"]) ∧
    (exempt5241 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 2 = ["ומתה", "פטור"]) ∧
    (exempt5241 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BorrowedWithOwner

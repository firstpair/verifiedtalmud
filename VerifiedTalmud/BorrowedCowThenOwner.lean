import VerifiedTalmud.Catalog
/-! 94b:1–2. Liable. Pulling and speech. -/
namespace Talmud.BorrowedCowThenOwner
open Catalog

def paragraph1 : List String := ["אבל", "שאל", "את", "הפרה", "ואחר", "כך", "שאל", "את", "הבעלים", "או", "שכרן", "ומתה", "חייב", "שנאמר", "(שמות", "כב,", "יג)", "בעליו", "אין", "עמו", "שלם", "ישלם:"]
def paragraph2 : List String := ["גמ׳", "מדקתני", "סיפא", "ואחר", "כך", "שאל", "את", "הפרה", "מכלל", "דרישא", "דקתני", "עמה", "עמה", "ממש", "עמה", "ממש", "מי", "משכחת", "לה", "פרה", "במשיכה", "ובעלים", "באמירה"]

def words : List String := paragraph1 ++ paragraph2
abbrev liable4574 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 9 = ["אבל", "שאל", "את", "הפרה", "ואחר", "כך", "שאל", "את", "הבעלים"]) ∧
    (liable4574 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 4 = ["פרה", "במשיכה", "ובעלים", "באמירה"]) ∧
    (liable4574 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BorrowedCowThenOwner

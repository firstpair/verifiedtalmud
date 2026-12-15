import VerifiedTalmud.Catalog
/-! 46b:8–10. The flags mark that enough daylight remains to eat an olive-bulk roasted, and that the owner wants to eat. The baraita requires only the time, even if he does not wish to eat. The disputants (Rabba and Rav Hisda in the English) are not named in the Hebrew of these paragraphs, so the module is unnamed. The flags mark the monetary loss and that time remains to eat. Because of the loss he resolves to eat an olive-bulk, and that is impossible without slaughter. -/
namespace Talmud.SinceHeMightWishToEat
open Catalog

def paragraph8 : List String := ["איתיביה", "בהמה", "המסוכנת", "לא", "ישחוט", "אלא", "כדי", "שיכול", "לאכול", "הימנה", "כזית", "צלי", "מבעוד", "יום", "יכול", "לאכול", "אע\"ג", "דלא", "בעי", "למיכל", "בשלמא", "לדידי", "דאמרי", "הואיל", "הואיל", "ואי", "בעי", "למיכל", "מצי", "אכיל", "משום", "הכי", "ישחוט", "אלא", "לדידך", "דאמרת", "לא", "אמרינן", "הואיל", "אמאי", "ישחוט"]
def paragraph9 : List String := ["אמר", "ליה", "משום", "הפסד", "ממונו", "ומשום", "הפסד", "ממונו", "שרינן", "איסורא", "דאורייתא"]
def paragraph10 : List String := ["אמר", "ליה", "אין", "משום", "הפסד", "ממונו", "גמר", "בלבו", "לאכול", "כזית", "ואי", "אפשר", "לכזית", "בשר", "בלא", "שחיטה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev maySlaughter (timeForOlive wantsToEat : Bool) : Bool := timeForOlive
abbrev permittedByLoss (loss timeLeft : Bool) : Bool := loss && timeLeft

theorem textualCase (w : Bool) :
    ((words.drop 6).take 8 = ["כדי", "שיכול", "לאכול", "הימנה", "כזית", "צלי", "מבעוד", "יום"]) ∧
    (maySlaughter true w = true ∧ maySlaughter false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (t : Bool) :
    ((words.drop 58).take 10 = ["גמר", "בלבו", "לאכול", "כזית", "ואי", "אפשר", "לכזית", "בשר", "בלא", "שחיטה"]) ∧
    (permittedByLoss true true = true ∧ permittedByLoss false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SinceHeMightWishToEat

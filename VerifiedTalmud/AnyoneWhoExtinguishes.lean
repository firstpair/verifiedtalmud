import VerifiedTalmud.Catalog
/-! 121a:3–4. The flag says whether the instruction is explicit. “Whoever extinguishes will not lose.” -/
namespace Talmud.AnyoneWhoExtinguishes
open Catalog

def paragraph3 : List String := ["מתני׳", "נכרי", "שבא", "לכבות", "אין", "אומרים", "לו", "כבה", "ואל", "תכבה", "מפני", "שאין", "שביתתו", "עליהן", "אבל", "קטן", "שבא", "לכבות", "אין", "שומעין", "לו", "מפני", "ששביתתו", "עליהן:"]
def paragraph4 : List String := ["גמ׳", "א\"ר", "אמי", "בדליקה", "התירו", "לומר", "כל", "המכבה", "אינו", "מפסיד", "נימא", "מסייע", "ליה", "נכרי", "שבא", "לכבות", "אין", "אומרים", "לו", "כבה", "ואל", "תכבה", "מפני", "שאין", "שביתתו", "עליהן", "כבה", "הוא", "דלא", "אמרינן", "ליה", "הא", "כל", "המכבה", "אינו", "מפסיד", "אמרינן", "ליה", "אימא", "סיפא", "אל", "תכבה", "לא", "אמרינן", "ליה", "וכל", "המכבה", "אינו", "מפסיד", "נמי", "לא", "אמרינן", "ליה", "אלא", "מהא", "ליכא", "למשמע", "מינה"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayAnnounce3372 (explicit : Bool) : Bool := !explicit

theorem textualCase  :
    ((words.drop 1).take 9 = ["נכרי", "שבא", "לכבות", "אין", "אומרים", "לו", "כבה", "ואל", "תכבה"]) ∧
    (mayAnnounce3372 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 7 = ["בדליקה", "התירו", "לומר", "כל", "המכבה", "אינו", "מפסיד"]) ∧
    (mayAnnounce3372 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnyoneWhoExtinguishes

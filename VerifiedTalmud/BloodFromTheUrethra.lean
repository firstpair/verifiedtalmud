import VerifiedTalmud.Catalog
/-! 56a:1–2. The flag says whether urine. Pure. -/
namespace Talmud.BloodFromTheUrethra
open Catalog

def paragraph1 : List String := ["ממקום", "טמא", "אינו", "דין", "שיהו", "טמאין", "דם", "היוצא", "מפי", "האמה", "יוכיח", "שבא", "ממקום", "טמא", "וטהור", "אף", "אתה", "אל", "תתמה", "על", "זה", "שאע\"פ", "שבא", "ממקום", "טומאה", "יהיה", "טהור", "ת\"ל", "זובו", "טמא", "וזאת", "לרבות", "מימי", "רגליו", "לטומאה"]
def paragraph2 : List String := ["דם", "היוצא", "מפי", "האמה", "מנלן", "דטהור", "דתניא", "יכול", "יהא", "דם", "היוצא", "מפיו", "ומפי", "האמה", "טמאין", "ת\"ל", "(ויקרא", "טו,", "ב)", "זובו", "טמא", "הוא", "הוא", "טמא", "ואין", "דם", "היוצא", "מפיו", "ומפי", "האמה", "טמא", "אלא", "טהור"]

def words : List String := paragraph1 ++ paragraph2
abbrev impure3808 (urine : Bool) : Bool := urine

theorem textualCase  :
    ((words.drop 30).take 5 = ["וזאת", "לרבות", "מימי", "רגליו", "לטומאה"]) ∧
    (impure3808 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 6 = ["דם", "היוצא", "מפי", "האמה", "מנלן", "דטהור"]) ∧
    (impure3808 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodFromTheUrethra

import VerifiedTalmud.Catalog
/-! 15b:5–6. The first flag marks a people that engaged in Torah, the second that it erred in judgment. God answers that Israel engaged in Torah and the nations did not, and that difference alone separates them. The flags are as before. Justice replies with Isaiah 28:7: these too reel through wine and stumble in judgment, so their study does not decide the matter. -/
namespace Talmud.JusticeAndTheStaggeringPriests
open Catalog

def paragraph5 : List String := ["אמרה", "מדת", "הדין", "לפני", "הקב\"ה", "רבונו", "של", "עולם", "מה", "נשתנו", "אלו", "מאלו", "אמר", "לה", "הקדוש", "ברוך", "הוא", "ישראל", "עסקו", "בתורה", "אומות", "העולם", "לא", "עסקו", "בתורה"]
def paragraph6 : List String := ["אמר", "ליה", "גם", "אלה", "ביין", "שגו", "ובשכר", "תעו", "פקו", "פליליה", "אין", "פקו", "אלא", "גיהנם", "שנאמר", "(שמואל", "א", "כה,", "לא)", "ולא", "תהיה", "זאת", "לך", "לפוקה", "ואין", "פליליה", "אלא", "דיינין", "שנאמר", "(שמות", "כא,", "כב)", "ונתן", "בפלילים"]

def words : List String := paragraph5 ++ paragraph6
abbrev deserves (studiedTorah erred : Bool) : Bool := studiedTorah && !erred

theorem textualCase (e : Bool) :
    ((words.drop 17).take 8 = ["ישראל", "עסקו", "בתורה", "אומות", "העולם", "לא", "עסקו", "בתורה"]) ∧
    (deserves true false = true ∧ deserves false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (t : Bool) :
    ((words.drop 27).take 6 = ["גם", "אלה", "ביין", "שגו", "ובשכר", "תעו"]) ∧
    (deserves t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.JusticeAndTheStaggeringPriests

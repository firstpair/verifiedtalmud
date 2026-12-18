import VerifiedTalmud.Catalog
/-! 30a:15–18. Use one line height as unit and hold margins fixed in that unit. Each internal gap has the height of one line. No conversion of fingerbreadths is assumed. Among splits with at least two letters inside, an outside majority forces the stated two and three split. This does not license any other split. -/
namespace Talmud.MarginsAndTheFiveLetterWord
open Catalog

def paragraph15 : List String := ["שיעור", "גליון", "מלמטה", "טפח", "מלמעלה", "ג'", "אצבעות", "ובין", "דף", "לדף", "כמלא", "ריוח", "רוחב", "שתי", "אצבעות", "ובחומשין", "מלמטה", "שלש", "אצבעות", "מלמעלה", "שתי", "אצבעות", "ובין", "דף", "לדף", "כמלא", "ריוח", "רוחב", "גודל"]
def paragraph16 : List String := ["ובין", "שיטה", "לשיטה", "כמלא", "שיטה", "ובין", "תיבה", "לתיבה", "כמלא", "אות", "קטנה", "ובין", "אות", "לאות", "כמלא", "חוט", "השערה"]
def paragraph17 : List String := ["אל", "ימעט", "אדם", "את", "הכתב", "לא", "מפני", "ריוח", "של", "מטה", "ולא", "מפני", "ריוח", "של", "מעלה", "ולא", "מפני", "ריוח", "שבין", "שיטה", "לשיטה", "ולא", "מפני", "ריוח", "שבין", "פרשה", "לפרשה"]
def paragraph18 : List String := ["נזדמנה", "לו", "תיבה", "בת", "חמש", "אותיות", "לא", "יכתוב", "שתים", "בתוך", "הדף", "ושלש", "חוץ", "לדף"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev height1964 (bottom top lines : Nat) := bottom + top + lines + (lines-1)

theorem textualCase (b t n : Nat) :
    ((words.drop 4).take 3 = ["מלמעלה", "ג'", "אצבעות"] ∧
     (words.drop 29).take 5 = ["ובין", "שיטה", "לשיטה", "כמלא", "שיטה"] ∧
     (words.drop 46).take 5 = ["אל", "ימעט", "אדם", "את", "הכתב"]) ∧
    (0 < n → height1964 b t (n+1) = height1964 b t n + 2) := by
  refine ⟨by decide, ?_⟩
  unfold height1964
  omega

theorem consequence (i o : Nat) :
    ((words.drop 73).take 14 = ["נזדמנה", "לו", "תיבה", "בת", "חמש", "אותיות", "לא", "יכתוב", "שתים", "בתוך", "הדף", "ושלש", "חוץ", "לדף"]) ∧
    (i + o = 5 → 2 ≤ i → (i < o ↔ i = 2 ∧ o = 3)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MarginsAndTheFiveLetterWord

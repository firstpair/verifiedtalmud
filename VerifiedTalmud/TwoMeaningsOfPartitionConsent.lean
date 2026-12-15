import VerifiedTalmud.Catalog
/-! 3a:2–5. Treat division as settled and vary separate consent to the wall. Compare the two premises after explicit wall consent in a divided courtyard. -/
namespace Talmud.TwoMeaningsOfPartitionConsent
open Catalog

def paragraph2 : List String := ["לישנא", "אחרינא", "אמרי", "לה", "סברוה", "מאי", "מחיצה", "פלוגתא", "דכתיב", "(במדבר", "לא,", "מג)", "ותהי", "מחצת", "העדה", "וכיון", "דרצו", "בונין", "את", "הכותל", "בעל", "כורחן", "אלמא", "היזק", "ראיה", "שמיה", "היזק"]
def paragraph3 : List String := ["אימא", "מאי", "מחיצה", "גודא", "(דתנן)", "מחיצת", "הכרם", "שנפרצה", "אומר", "לו", "גדור", "נפרצה", "אומר", "לו", "גדור", "נתיאש", "הימנה", "ולא", "גדרה", "הרי", "זה", "קידש", "וחייב", "באחריותה"]
def paragraph4 : List String := ["וטעמא", "דרצו", "הא", "לא", "רצו", "אין", "מחייבין", "אותו", "אלמא", "היזק", "ראיה", "לאו", "שמיה", "היזק"]
def paragraph5 : List String := ["אי", "הכי", "בונין", "את", "הכותל", "בונין", "אותו", "מבעי", "ליה", "אלא", "מאי", "פלוגתא", "אי", "הכי", "שרצו", "לעשות", "מחיצה", "שרצו", "לחצות", "מבעי", "ליה", "כדאמרי", "אינשי", "תא", "נעביד", "פלוגתא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev enforceWall (divided wallConsent privacyHarm : Bool) := divided && (wallConsent || privacyHarm)

theorem textualCase (w : Bool) :
    ((words.drop 5).take 3 = ["מאי", "מחיצה", "פלוגתא"] ∧
     (words.drop 17).take 5 = ["בונין", "את", "הכותל", "בעל", "כורחן"]) ∧
    (enforceWall true w true ≠ enforceWall true w false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (h : Bool) :
    ((words.drop 27).take 4 = ["אימא", "מאי", "מחיצה", "גודא"] ∧
     (words.drop 51).take 8 = ["וטעמא", "דרצו", "הא", "לא", "רצו", "אין", "מחייבין", "אותו"]) ∧
    (enforceWall true true h = true ∧ enforceWall true false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TwoMeaningsOfPartitionConsent

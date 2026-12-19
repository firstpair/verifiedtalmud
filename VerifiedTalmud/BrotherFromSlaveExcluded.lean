import VerifiedTalmud.Catalog
/-! 22a:10–11. Newborn. The flag says whether from a slave woman. -/
namespace Talmud.BrotherFromSlaveExcluded
open Catalog

def paragraph10 : List String := ["ומ\"ש", "מעריות", "ערוה", "לכל", "מסורה", "עדות", "לבית", "דין", "מסורה", "וגר", "שנתגייר", "כקטן", "שנולד", "דמי:"]
def paragraph11 : List String := ["מתני׳", "מי", "שיש", "לו", "אח", "מכל", "מקום", "זוקק", "את", "אשת", "אחיו", "ליבום", "ואחיו", "הוא", "לכל", "דבר", "חוץ", "ממי", "שיש", "לו", "אח", "מן", "השפחה", "ומן", "העובדת", "כוכבים", "מי", "שיש", "לו", "בן", "מכל", "מקום", "פוטר", "אשת", "אביו", "מן", "היבום", "וחייב", "על", "מכתו", "ועל", "קללתו", "ובנו", "לכל", "דבר", "חוץ", "ממי", "שיש", "לו", "בן", "מן", "השפחה", "ומן", "העובדת", "כוכבים:"]

def words : List String := paragraph10 ++ paragraph11
abbrev brother4870 (slaveMother : Bool) : Bool := !slaveMother

theorem textualCase  :
    ((words.drop 9).take 5 = ["וגר", "שנתגייר", "כקטן", "שנולד", "דמי:"]) ∧
    (brother4870 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 7 = ["חוץ", "ממי", "שיש", "לו", "אח", "מן", "השפחה"]) ∧
    (brother4870 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BrotherFromSlaveExcluded

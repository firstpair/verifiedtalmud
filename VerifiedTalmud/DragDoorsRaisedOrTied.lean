import VerifiedTalmud.Catalog
/-! 101a:1–2. Only if it is raised off the ground. The first flag marks a raised door, the second one tied and hanging. When they are tied and hanging one may close with them on Shabbat. The flags mark tied and hanging. -/
namespace Talmud.DragDoorsRaisedOrTied
open Catalog

def paragraph1 : List String := ["מתני׳", "הדלת", "שבמוקצה", "וחדקים", "שבפרצה", "ומחצלות", "אין", "נועלין", "בהן", "אלא", "אם", "כן", "גבוהים", "מן", "הארץ:"]
def paragraph2 : List String := ["גמ׳", "ורמינהו", "דלת", "הנגררת", "ומחצלת", "הנגררת", "וקנקן", "הנגרר", "בזמן", "שקשורין", "ותלויין", "נועלין", "בהן", "בשבת", "ואין", "צריך", "לומר", "ביום", "טוב"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayCloseM (raised tiedHanging : Bool) : Bool := raised
abbrev mayCloseB (tied hanging : Bool) : Bool := tied && hanging

theorem textualCase (t : Bool) :
    ((words.drop 6).take 8 = ["אין", "נועלין", "בהן", "אלא", "אם", "כן", "גבוהים", "מן"]) ∧
    (mayCloseM true t = true ∧ mayCloseM false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    ((words.drop 23).take 6 = ["בזמן", "שקשורין", "ותלויין", "נועלין", "בהן", "בשבת"]) ∧
    (mayCloseB true true = true ∧ mayCloseB true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DragDoorsRaisedOrTied

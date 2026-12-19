import VerifiedTalmud.Catalog
/-! 44a:1–2. The flag says whether Beit Shammai. Not. -/
namespace Talmud.ThoughtLikeDeed
open Catalog

def paragraph1 : List String := ["גמ׳", "מנהני", "מילי", "דתנו", "רבנן", "(שמות", "כב,", "ח)", "על", "כל", "דבר", "פשע", "בית", "שמאי", "אומרים", "מלמד", "שחייב", "על", "המחשבה", "כמעשה", "ובית", "הלל", "אומרים", "אינו", "חייב", "עד", "שישלח", "בו", "יד", "שנאמר", "(שמות", "כב,", "ז)", "אם", "לא", "שלח", "ידו", "במלאכת", "רעהו", "אמרו", "להן", "ב\"ש", "לב\"ה", "והלא", "כבר", "נאמר", "על", "כל", "דבר", "פשע", "אמרו", "להן", "ב\"ה", "לב\"ש", "והלא", "כבר", "נאמר", "אם", "לא", "שלח", "ידו", "במלאכת", "רעהו"]
def paragraph2 : List String := ["א\"כ", "מה", "תלמוד", "לומר", "על", "כל", "דבר", "פשע", "שיכול", "אין", "לי", "אלא", "הוא", "אמר", "לעבדו", "ולשלוחו", "מנין", "תלמוד", "לומר", "על", "כל", "דבר", "פשע:"]

def words : List String := paragraph1 ++ paragraph2
abbrev liableThought5532 (shammai : Bool) : Bool := shammai

theorem textualCase  :
    ((words.drop 12).take 8 = ["בית", "שמאי", "אומרים", "מלמד", "שחייב", "על", "המחשבה", "כמעשה"]) ∧
    (liableThought5532 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 9 = ["ובית", "הלל", "אומרים", "אינו", "חייב", "עד", "שישלח", "בו", "יד"]) ∧
    (liableThought5532 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThoughtLikeDeed

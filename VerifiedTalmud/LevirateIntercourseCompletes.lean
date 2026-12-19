import VerifiedTalmud.Catalog
/-! 14a:1–2. The flag says whether intercourse. Two lessons. -/
namespace Talmud.LevirateIntercourseCompletes
open Catalog

def paragraph1 : List String := ["(דברים", "כה,", "ה)", "יבמה", "יבא", "עליה", "ולקחה", "לו", "לאשה", "ואימא", "לכולה", "מילתא", "כאשה", "לא", "סלקא", "דעתך", "דתניא", "יכול", "יהו", "כסף", "ושטר", "גומרים", "בה", "כדרך", "שהביאה", "גומרת", "בה", "תלמוד", "לומר", "(דברים", "כה,", "ה)", "ויבמה", "ביאה", "גומרת", "בה", "ואין", "כסף", "ושטר", "גומרים", "בה"]
def paragraph2 : List String := ["ואימא", "מאי", "ויבמה", "דבעל", "כרחה", "מיבם", "אם", "כן", "לימא", "קרא", "ויבם", "מאי", "ויבמה", "שמעת", "מינה", "תרתי:"]

def words : List String := paragraph1 ++ paragraph2
abbrev completes4581 (intercourse : Bool) : Bool := intercourse

theorem textualCase  :
    ((words.drop 33).take 8 = ["ביאה", "גומרת", "בה", "ואין", "כסף", "ושטר", "גומרים", "בה"]) ∧
    (completes4581 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 53).take 4 = ["ויבמה", "שמעת", "מינה", "תרתי:"]) ∧
    (completes4581 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevirateIntercourseCompletes

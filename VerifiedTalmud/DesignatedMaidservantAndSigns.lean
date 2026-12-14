import VerifiedTalmud.Catalog
/-! 18a:6–7. The first flag marks a maidservant whom the master designated as a wife, the second that she shows signs of puberty. Once designated, she is a wife and the signs do not free her. If she was not designated, the signs free her in addition to the other ways of release. -/
namespace Talmud.DesignatedMaidservantAndSigns
open Catalog

def paragraph6 : List String := ["אמר", "מר", "יש", "בעברי", "שאין", "בעבריה", "ורמינהי", "יתירה", "עליו", "אמה", "העבריה", "שקונה", "עצמה", "בסימנין", "אמר", "רב", "ששת", "כגון", "שיעדה"]
def paragraph7 : List String := ["יעדה", "פשיטא", "גיטא", "בעיא", "מהו", "דתימא", "לא", "ליבטלה", "הילכתא", "מינה", "קמ\"ל", "אי", "הכי", "אמאי", "יוצאה", "בסימנין", "ה\"ק", "אם", "לא", "יעדה", "יוצאה", "אף", "בסימנין:"]

def words : List String := paragraph6 ++ paragraph7
abbrev freedBySigns (designated showsSigns : Bool) : Bool := showsSigns && !designated

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 14).take 4 = ["אמר", "רב", "ששת", "כגון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 14).take 5 = ["אמר", "רב", "ששת", "כגון", "שיעדה"]) ∧
    (freedBySigns true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 36).take 5 = ["אם", "לא", "יעדה", "יוצאה", "אף"]) ∧
    (freedBySigns false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DesignatedMaidservantAndSigns

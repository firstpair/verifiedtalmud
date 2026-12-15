import VerifiedTalmud.Catalog
/-! 4b:5–6. A Samaritan, an uncircumcised man and a Jewish transgressor: three. The first flag marks a transgressor in another matter, the second that the uncircumcised case is already listed. Another matter would repeat that case. -/
namespace Talmud.TransgressorForOneMatter
open Catalog

def paragraph5 : List String := ["לימא", "מסייע", "ליה", "הכל", "שוחטין", "ואפילו", "כותי", "ואפילו", "ערל", "ואפילו", "ישראל", "מומר", "האי", "ערל", "ה\"ד", "אילימא", "מתו", "אחיו", "מחמת", "מילה", "האי", "ישראל", "מעליא", "הוא", "אלא", "פשיטא", "מומר", "לערלות", "וקא", "סבר", "מומר", "לדבר", "אחד", "לא", "הוי", "מומר", "לכל", "התורה", "כולה"]
def paragraph6 : List String := ["אימא", "סיפא", "ואפילו", "ישראל", "מומר", "האי", "מומר", "ה\"ד", "אי", "מומר", "לדבר", "אחר", "היינו", "מומר", "לערלות", "אלא", "לאו", "מומר", "לאותו", "דבר", "וכדרבא"]

def words : List String := paragraph5 ++ paragraph6
abbrev slaughterers (samaritan uncircumcised transgressor : Bool) : Nat := (if samaritan then 1 else 0) + (if uncircumcised then 1 else 0) + (if transgressor then 1 else 0)
abbrev redundant (otherMatter uncircumcisedListed : Bool) : Bool := otherMatter && uncircumcisedListed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 59).take 1 = ["וכדרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 3).take 9 = ["הכל", "שוחטין", "ואפילו", "כותי", "ואפילו", "ערל", "ואפילו", "ישראל", "מומר"]) ∧
    (slaughterers true true true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 47).take 7 = ["אי", "מומר", "לדבר", "אחר", "היינו", "מומר", "לערלות"]) ∧
    (redundant o true = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TransgressorForOneMatter

import VerifiedTalmud.Catalog
/-! 17a:5–6. Let g be the duration of Gehenna and s theirs. The paragraph applies Hannah’s verse to them. The flags mark the fairest people and residents of Meḥoza. Rabbi Yitzḥak bar Avin, who speaks first, is not linked. -/
namespace Talmud.GehennaEndsTheyDoNot
open Catalog

def paragraph5 : List String := ["גיהנם", "כלה", "והן", "אינן", "כלין", "שנאמר", "(תהלים", "מט,", "טו)", "וצורם", "לבלות", "שאול", "(מזבול", "לו)", "וכל", "כך", "למה", "מפני", "שפשטו", "ידיהם", "בזבול", "שנאמר", "מזבול", "לו", "ואין", "זבול", "אלא", "בית", "המקדש", "שנאמר", "(מלכים", "א", "ח,", "יג)", "בנה", "בניתי", "בית", "זבול", "לך", "ועליהם", "אמרה", "חנה", "(שמואל", "א", "ב,", "י)", "ה'", "יחתו", "מריביו"]
def paragraph6 : List String := ["א\"ר", "יצחק", "בר", "אבין", "ופניהם", "דומין", "לשולי", "קדירה", "ואמר", "רבא", "ואינהו", "משפירי", "שפירי", "בני", "מחוזא", "ומקריין", "בני", "גיהנם"]

def words : List String := paragraph5 ++ paragraph6
abbrev calledSonsOfGehenna (fairest ofMehoza : Bool) := fairest && ofMehoza

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 57).take 2 = ["ואמר", "רבא"]) else
  if p = «hannah» then decide ((words.drop 41).take 1 = ["חנה"]) else
  false

theorem textualCase (g extra s : Nat) :
    (inPassage «rava» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 0).take 5 = ["גיהנם", "כלה", "והן", "אינן", "כלין"]) ∧
    (g + extra = s → 0 < extra → g < s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 59).take 8 = ["ואינהו", "משפירי", "שפירי", "בני", "מחוזא", "ומקריין", "בני", "גיהנם"]) ∧
    (calledSonsOfGehenna true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.GehennaEndsTheyDoNot

import VerifiedTalmud.Catalog
/-! 34b:3–4. The flags mark that the passages sit in four compartments and that the groove between them is visible. All agree that a thread or cord separates the passages and that without a visible groove they are invalid. The flags mark Rabbi’s view and that the four passages were written on one hide. Rabbi requires a space between them; the Sages do not. -/
namespace Talmud.FourPassagesOnOneHide
open Catalog

def paragraph3 : List String := ["ת\"ר", "יכול", "יכתבם", "על", "ד'", "עורות", "ויניחם", "בד'", "בתים", "בד'", "עורות", "ת\"ל", "(שמות", "יג,", "ט)", "ולזכרון", "בין", "עיניך", "זכרון", "אחד", "אמרתי", "לך", "ולא", "ב'", "וג'", "זכרונות", "הא", "כיצד", "כותבן", "על", "ד'", "עורות", "ומניחן", "בד'", "בתים", "בעור", "אחד"]
def paragraph4 : List String := ["ואם", "כתבן", "בעור", "אחד", "והניחן", "בד'", "בתים", "יצא", "וצריך", "שיהא", "ריוח", "ביניהן", "דברי", "רבי", "וחכ\"א", "אינו", "צריך", "ושוין", "שנותן", "חוט", "או", "משיחה", "בין", "כל", "אחת", "ואחת", "ואם", "אין", "חריצן", "ניכר", "פסולות"]

def words : List String := paragraph3 ++ paragraph4
abbrev validHead (fourCompartments grooveVisible : Bool) : Bool := fourCompartments && grooveVisible
abbrev needsSpace (rabbiView oneHide : Bool) : Bool := rabbiView && oneHide

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 47).take 4 = ["ריוח", "ביניהן", "דברי", "רבי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 63).take 5 = ["ואם", "אין", "חריצן", "ניכר", "פסולות"]) ∧
    (validHead true true = true ∧ validHead c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 45).take 6 = ["וצריך", "שיהא", "ריוח", "ביניהן", "דברי", "רבי"]) ∧
    (needsSpace true true = true ∧ needsSpace false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.FourPassagesOnOneHide

import VerifiedTalmud.Catalog
/-! 15b:14–15. Rav Ḥisda in Mar Ukva’s name: I am on him from above and you from below; flags: judged from above, from below. The mighty is God, the coals of broom are Gehenna: both judgments apply. -/
namespace Talmud.ArrowsOfTheMightyAndCoalsOfBroom
open Catalog

def paragraph14 : List String := ["אמר", "רב", "חסדא", "אמר", "מר", "עוקבא", "כל", "המספר", "לשון", "הרע", "אומר", "הקב\"ה", "[לשר", "של]", "גיהנם", "אני", "עליו", "מלמעלה", "ואתה", "עליו", "מלמטה", "נדוננו", "שנאמר", "(תהלים", "קכ,", "ד)", "חצי", "גבור", "שנונים", "עם", "גחלי", "רתמים", "אין", "חץ", "אלא", "לשון", "שנאמר", "(ירמיהו", "ט,", "ז)", "חץ", "שחוט", "לשונם", "מרמה", "דבר"]
def paragraph15 : List String := ["ואין", "גבור", "אלא", "הקב\"ה", "שנאמר", "(ישעיהו", "מב,", "יג)", "ה'", "כגבור", "יצא", "גחלי", "רתמים", "היינו", "גיהנם"]

def words : List String := paragraph14 ++ paragraph15
abbrev judged (above below : Bool) : Bool := above && below

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «mar-ukva» then decide ((words.drop 4).take 2 = ["מר", "עוקבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 15).take 6 = ["אני", "עליו", "מלמעלה", "ואתה", "עליו", "מלמטה"]) ∧
    (judged true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 56).take 4 = ["גחלי", "רתמים", "היינו", "גיהנם"]) ∧
    (judged true true = true ∧ judged false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ArrowsOfTheMightyAndCoalsOfBroom

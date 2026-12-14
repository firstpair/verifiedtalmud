import VerifiedTalmud.Catalog
/-! 8a:13–14. The flags mark what one sees and that the woman is present. Rava says the evil inclination rules only over what the eyes see. Rabba explains Rabbi Yehuda’s concern for the sota who may leave acquitted. The flags are as before. Rava resolves the contradiction between two statements of Rabbi Yehuda; once she has left, she is not seen and there is no concern. -/
namespace Talmud.EvilInclinationAndTheEyes
open Catalog

def paragraph13 : List String := ["אמר", "רבה", "הכא", "טעמא", "מאי", "שמא", "תצא", "מב\"ד", "זכאית", "ויתגרו", "בה", "פרחי", "כהונה", "התם", "הא", "מסתלקא", "וכי", "תימא", "אתי", "לאיגרויי", "באחרניית'", "האמר", "רבא", "גמירי", "דאין", "יצר", "הרע", "שולט", "אלא", "במה", "שעיניו", "רואות"]
def paragraph14 : List String := ["אמר", "רבא", "דר'", "יהודה", "אדר'", "יהודה", "קשיא", "דרבנן", "אדרבנן", "ל\"ק", "אלא", "אמר", "רבא", "דר'", "יהודה", "אדר'", "יהודה", "ל\"ק", "כדשנין"]

def words : List String := paragraph13 ++ paragraph14
abbrev tempted (sees : Bool) (present : Bool) : Bool := sees && present

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["אמר", "רבה", "הכא"]) else
  if p = «rava» then decide ((words.drop 21).take 3 = ["האמר", "רבא", "גמירי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 34).take 5 = ["דר'", "יהודה", "אדר'", "יהודה", "קשיא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 8 = ["דאין", "יצר", "הרע", "שולט", "אלא", "במה", "שעיניו", "רואות"]) ∧
    (tempted true true = true ∧ tempted false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 5 = ["דר'", "יהודה", "אדר'", "יהודה", "קשיא"]) ∧
    (tempted s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EvilInclinationAndTheEyes

import VerifiedTalmud.Catalog
/-! 108a:13–14. Nothing should remain of them or of their multitude; the model leaves nothing when neither remains. The decree was sealed against Noah too, but he found favor; with the decree sealed, he is saved exactly when he found favor. -/
namespace Talmud.NoahAlsoUnderTheDecree
open Catalog

def paragraph13 : List String := ["א\"ר", "אלעזר", "מלמד", "שזקף", "עצמו", "כמקל", "ועמד", "לפני", "הקב\"ה", "ואמר", "לפניו", "רבש\"ע", "לא", "מהם", "ולא", "מהמונם", "ולא", "מהמהם", "ולא", "נה", "בהם"]
def paragraph14 : List String := ["(ואף", "על", "נח", "נחתם", "גזר", "דין", "שנא'", "ולא", "נח", "בהם)", "תנא", "דבי", "ר'", "ישמעאל", "אף", "על", "נח", "נחתך", "גזר", "דין", "אלא", "שמצא", "חן", "בעיני", "ה'", "שנאמר", "(בראשית", "ו,", "ז)", "נחמתי", "כי", "עשיתם", "ונח", "מצא", "חן", "בעיני", "ה'"]

def words : List String := paragraph13 ++ paragraph14
abbrev nothingLeft (fromThem fromMultitude : Bool) := !fromThem && !fromMultitude
abbrev saved (decreeSealed foundFavor : Bool) := !decreeSealed || foundFavor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 34).take 1 = ["ישמעאל"]) else
  if p = «noah» then decide ((words.drop 53).take 1 = ["ונח"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «noah» = true ∧
     (words.drop 12).take 9 = ["לא", "מהם", "ולא", "מהמונם", "ולא", "מהמהם", "ולא", "נה", "בהם"]) ∧
    (nothingLeft false m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «noah» = true ∧
     (words.drop 35).take 10 = ["אף", "על", "נח", "נחתך", "גזר", "דין", "אלא", "שמצא", "חן", "בעיני"]) ∧
    (saved true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.NoahAlsoUnderTheDecree

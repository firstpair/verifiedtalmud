import VerifiedTalmud.Catalog
/-! 63a:6. Hold fixed the minor’s ineffective appointment for receipt. Received means delivery into her own hand. Contrast allowing any effective mode of divorce with requiring an explicit delivery appointment, absent in the case. -/
namespace Talmud.RavasArgumentFromActualReceipt
open Catalog

def words : List String := ["אמר", "רבא", "תא", "שמע", "קטנה", "שאמרה", "התקבל", "לי", "גיטי", "אינו", "גט", "עד", "שיגיע", "גט", "לידה", "כי", "מטי", "גיטא", "לידה", "מיהא", "מגרשה", "ואמאי", "והא", "לאו", "שליח", "להולכה", "שוייה", "אלא", "אמרינן", "כיון", "שנתן", "עיניו", "לגרשה", "מימר", "אמר", "תיגרש", "כל", "היכי", "דמגרשה", "ה\"נ", "כיון", "שנתן", "עיניו", "לגרשה", "מימר", "אמר", "תיגרש", "כל", "היכי", "דמגרשה"]

abbrev effective (broadIntent received : Bool) := broadIntent && received

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 6 = ["אינו", "גט", "עד", "שיגיע", "גט", "לידה"]) ∧
    (effective i false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 5 = ["והא", "לאו", "שליח", "להולכה", "שוייה"] ∧
     (words.drop 35).take 4 = ["תיגרש", "כל", "היכי", "דמגרשה"]) ∧
    (effective true r ≠ effective false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RavasArgumentFromActualReceipt

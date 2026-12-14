import VerifiedTalmud.Catalog
/-! 25a:7–8. Rava argues from the mishnah that sends the heifer back to the herd before its neck is broken. The mishnah lets it graze with the herd, which fits only the case where it was not yet forbidden. -/
namespace Talmud.HeiferForbiddenAlive
open Catalog

def paragraph7 : List String := ["ורב", "המנונא", "אמר", "לך", "לא", "נשתמיט", "תנא", "דנשמעינן", "עגלה", "בשחיטה", "כשרה", "דתימא", "ר\"ש", "היא"]
def paragraph8 : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "מדתנן", "עגלה", "ערופה", "אינה", "כן", "עד", "שלא", "נערפה", "תצא", "ותרעה", "בעדר", "ואי", "אמרת", "מחיים", "אמאי", "תצא", "ותרעה", "בעדר", "הא", "איתסרא", "לה", "מחיים"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayRejoinHerd (forbiddenAlive : Bool) := !forbiddenAlive

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 30).take 11 = ["ואי", "אמרת", "מחיים", "אמאי", "תצא", "ותרעה", "בעדר", "הא", "איתסרא", "לה", "מחיים"]) ∧
    (mayRejoinHerd f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 24).take 6 = ["עד", "שלא", "נערפה", "תצא", "ותרעה", "בעדר"]) ∧
    (mayRejoinHerd false = true ∧ mayRejoinHerd true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeiferForbiddenAlive

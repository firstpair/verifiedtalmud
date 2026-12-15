import VerifiedTalmud.Catalog
/-! 72b:4–8. First flag: the husband said from today; second: the view of Rabbi Yose, that the date of the document shows when it takes effect. Without from today the bill is valid only on Rabbi Yose’s view, so Rava is taken to rule like him; Rav Huna remains in doubt. First flag: the wording means after death; second: from today was said. When I die is like if I die and is valid; when I am dead means after death and is no bill of divorce. -/
namespace Talmud.WhenIAmDeadIsAfterDeath
open Catalog

def paragraph4 : List String := ["אלא", "מספקא", "ליה", "אי", "הלכה", "כר'", "יוסי", "בעל", "פה", "או", "אין", "הלכה"]
def paragraph5 : List String := ["ומי", "מספקא", "ליה", "והאמר", "רבא", "ה\"ז", "גיטיך", "אם", "מתי", "ושאני", "מת", "ה\"ז", "גט", "כשאמות", "ולאחר", "מיתה", "אין", "זה", "גט"]
def paragraph6 : List String := ["היכי", "דמי", "אילימא", "דאמר", "לה", "מהיום", "ורבנן", "צריכא", "למימר", "והתנן", "מהיום", "אם", "מתי", "ה\"ז", "גט", "ואלא", "לאו", "דלא", "אמר", "לה", "מהיום", "ור'", "יוסי", "ש\"מ", "הלכה", "כר'", "יוסי"]
def paragraph7 : List String := ["לרבא", "פשיטא", "ליה", "לרב", "הונא", "מספקא", "ליה"]
def paragraph8 : List String := ["ואב\"א", "לעולם", "דאמר", "לה", "מהיום", "ורבנן", "והני", "לישני", "איצטריכי", "ליה", "שאני", "מת", "כאם", "מתי", "דמי", "כשאמות", "כלאחר", "מיתה", "דמי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev validGet (fromToday yoseView : Bool) : Bool := fromToday || yoseView
abbrev validForm (afterDeath fromToday : Bool) : Bool := fromToday && !afterDeath

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 2 = ["והאמר", "רבא"]) else
  if p = «rav-huna» then decide ((words.drop 61).take 2 = ["לרב", "הונא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 2 = ["כר'", "יוסי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 46).take 8 = ["ואלא", "לאו", "דלא", "אמר", "לה", "מהיום", "ור'", "יוסי"]) ∧
    (validGet false true = true ∧ validGet false false = false ∧ validGet true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 75).take 9 = ["שאני", "מת", "כאם", "מתי", "דמי", "כשאמות", "כלאחר", "מיתה", "דמי"]) ∧
    (validForm false true = true ∧ validForm true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WhenIAmDeadIsAfterDeath

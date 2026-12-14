import VerifiedTalmud.Catalog
/-! 97a:4–6. One who suspects, when those he suspects are innocent. The hand was healed while still in the bosom, step zero. It turned leprous only once drawn out, step one. -/
namespace Talmud.SuspectingTheInnocent
open Catalog

def paragraph4 : List String := ["אמר", "ריש", "לקיש", "החושד", "בכשרים", "לוקה", "בגופו", "דכתיב", "(שמות", "ד,", "א)", "והן", "לא", "יאמינו", "לי", "וגו'", "וגליא", "קמי", "קוב\"ה", "דמהימני", "ישראל", "אמר", "לו", "הן", "מאמינים", "בני", "מאמינים", "ואתה", "אין", "סופך", "להאמין"]
def paragraph5 : List String := ["הן", "מאמינים", "דכתיב", "(שמות", "ד,", "לא)", "ויאמן", "העם", "בני", "מאמינים", "(בראשית", "טו,", "ו)", "והאמין", "בי\"י", "אתה", "אין", "סופך", "להאמין", "שנאמר", "(במדבר", "כ,", "יב)", "יען", "לא", "האמנתם", "בי", "וגו'", "ממאי", "דלקה", "דכתיב", "(שמות", "ד,", "ו)", "ויאמר", "ה'", "לו", "עוד", "הבא", "נא", "ידך", "בחיקך", "וגו':"]
def paragraph6 : List String := ["אמר", "רבא", "ואיתימא", "רבי", "יוסי", "בר'", "חנינא", "מדה", "טובה", "ממהרת", "לבא", "ממדת", "פורענות", "דאילו", "במדת", "פורענות", "כתיב", "(שמות", "ד,", "ו)", "ויוציאה", "והנה", "ידו", "מצורעת", "כשלג", "ואילו", "במדה", "טובה", "כתיב", "ויוציאה", "מחיקו", "והנה", "שבה", "כבשרו", "מחיקו", "הוא", "דשבה", "כבשרו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev stricken (suspects targetInnocent : Bool) := suspects && targetInnocent
abbrev sooner (goodStep punishStep : Nat) : Prop := goodStep < punishStep

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 4 = ["אמר", "ריש", "לקיש", "החושד"]) else
  if p = «rava» then decide ((words.drop 74).take 3 = ["אמר", "רבא", "ואיתימא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 76).take 3 = ["ואיתימא", "רבי", "יוסי"]) else
  false

theorem textualCase (s i : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 3).take 4 = ["החושד", "בכשרים", "לוקה", "בגופו"]) ∧
    (stricken s i = true ↔ s = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 81).take 6 = ["מדה", "טובה", "ממהרת", "לבא", "ממדת", "פורענות"]) ∧
    (sooner 0 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SuspectingTheInnocent

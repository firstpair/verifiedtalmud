import VerifiedTalmud.Catalog
/-! 59b:23–24. He recited “the young lions roar for prey” and two thighs came down from heaven; the lions ate one and left one, which he brought to the study hall. Nothing impure descends from heaven, so whatever came down from heaven is pure whatever it looks like. The first flag says it came from heaven, the second that it looks like an impure animal. -/
namespace Talmud.MeatFromHeavenPure
open Catalog

def paragraph23 : List String := ["מי", "איכא", "בשר", "היורד", "מן", "השמים", "אין", "כי", "הא", "דר\"ש", "בן", "חלפתא", "הוה", "קאזיל", "באורחא", "פגעו", "בו", "הנך", "אריותא", "דהוו", "קא", "נהמי", "לאפיה", "אמר", "(תהלים", "קד,", "כא)", "הכפירים", "שואגים", "לטרף", "נחיתו", "ליה", "תרתי", "אטמתא", "חדא", "אכלוה", "וחדא", "שבקוה", "אייתיה", "ואתא", "לבי", "מדרשא", "בעי", "עלה", "דבר", "טמא", "הוא", "זה", "או", "דבר", "טהור", "א\"ל", "אין", "דבר", "טמא", "יורד", "מן", "השמים"]
def paragraph24 : List String := ["בעי", "מיניה", "ר'", "זירא", "מר'", "אבהו", "ירדה", "לו", "דמות", "חמור", "מהו", "א\"ל", "יארוד", "נאלא", "הא", "אמרי", "ליה", "אין", "דבר", "טמא", "יורד", "מן", "השמים:"]

def words : List String := paragraph23 ++ paragraph24
abbrev legsLeft (fell eaten : Nat) : Nat := fell - eaten
abbrev pureFromHeaven (fromHeaven looksImpure : Bool) : Bool := fromHeaven || !looksImpure

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-chalafta» then decide ((words.drop 9).take 4 = ["דר\"ש", "בן", "חלפתא", "הוה"]) else
  if p = «rav-zera» then decide ((words.drop 60).take 3 = ["ר'", "זירא", "מר'"]) else
  if p = «rabbi-abahu» then decide ((words.drop 62).take 3 = ["מר'", "אבהו", "ירדה"]) else
  false

theorem textualCase  :
    (inPassage «shimon-b-chalafta» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 30).take 8 = ["נחיתו", "ליה", "תרתי", "אטמתא", "חדא", "אכלוה", "וחדא", "שבקוה"]) ∧
    (legsLeft 2 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «shimon-b-chalafta» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 72).take 8 = ["הא", "אמרי", "ליה", "אין", "דבר", "טמא", "יורד", "מן"]) ∧
    (pureFromHeaven true l = true ∧ pureFromHeaven false true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MeatFromHeavenPure

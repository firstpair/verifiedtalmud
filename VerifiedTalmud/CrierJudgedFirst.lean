import VerifiedTalmud.Catalog
/-! 93a:4–5. Rabbi Yitzḥak: woe to the one who cries out more than to the one he cries out against. Both are included, but the one who cries out is judged first. The first flag marks the one who cries out, the second the one cried against. Abimelech wished on Sarah children with covered eyes, and it was fulfilled in her son Isaac, whose eyes were dim with age. Abimelech king of Gerar has no catalog entry and is left unnamed. -/
namespace Talmud.CrierJudgedFirst
open Catalog

def paragraph4 : List String := ["אמר", "רבי", "יצחק", "אוי", "לו", "לצועק", "יותר", "מן", "הנצעק", "תניא", "נמי", "הכי", "אחד", "הצועק", "ואחד", "הנצעק", "במשמע", "אלא", "שממהרין", "לצועק", "יותר", "מן", "הנצעק"]
def paragraph5 : List String := ["ואמר", "רבי", "יצחק", "לעולם", "אל", "תהי", "קללת", "הדיוט", "קלה", "בעיניך", "שהרי", "אבימלך", "קלל", "את", "שרה", "ונתקיים", "בזרעה", "שנאמר", "(בראשית", "כ,", "טז)", "הנה", "הוא", "לך", "כסות", "עינים", "אמר", "לה", "הואיל", "וכסית", "ממני", "ולא", "גילית", "שהוא", "אישך", "וגרמת", "אלי", "הצער", "הזה", "יהי", "רצון", "שיהו", "לך", "בני", "כסויי", "עינים", "ונתקיים", "בזרעה", "דכתיב", "(בראשית", "כז,", "א)", "ויהי", "כי", "זקן", "יצחק", "ותכהין", "עיניו", "מראות"]

def words : List String := paragraph4 ++ paragraph5
abbrev judgedFirst (crier accused : Bool) : Bool := crier
abbrev fulfilledIn (cursed : Person) : Person := if cursed = «sarah» then «isaac» else cursed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 4 = ["אמר", "רבי", "יצחק", "אוי"]) else
  if p = «sarah» then decide ((words.drop 35).take 3 = ["קלל", "את", "שרה"]) else
  if p = «isaac» then decide ((words.drop 76).take 3 = ["כי", "זקן", "יצחק"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «sarah» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 17).take 6 = ["אלא", "שממהרין", "לצועק", "יותר", "מן", "הנצעק"]) ∧
    (judgedFirst true a = true ∧ judgedFirst false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «sarah» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 38).take 2 = ["ונתקיים", "בזרעה"]) ∧
    (fulfilledIn «sarah» = «isaac») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrierJudgedFirst

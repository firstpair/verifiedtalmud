import VerifiedTalmud.Catalog
/-! 29a:6–9. Rava: careful the first, second and third years, not beyond; Abaye then objects that a protest out of his presence should not count. The flag says the years of use were consecutive; scattered years do not establish presumptive ownership. -/
namespace Talmud.ThreeConsecutiveYearsAndTheDeed
open Catalog

def paragraph6 : List String := ["אלא", "אמר", "רבא", "שתא", "קמייתא", "מיזדהר", "איניש", "בשטריה", "תרתי", "ותלת", "מיזדהר", "טפי", "לא", "מיזדהר"]
def paragraph7 : List String := ["אמר", "ליה", "אביי", "אלא", "מעתה", "מחאה", "שלא", "בפניו", "לא", "תיהוי", "מחאה", "דאמר", "ליה", "אי", "מחית", "באפאי", "הוה", "מיזדהרנא", "בשטראי"]
def paragraph8 : List String := ["דאמר", "ליה", "חברך", "חברא", "אית", "ליה", "וחברא", "דחברך", "חברא", "אית", "ליה"]
def paragraph9 : List String := ["אמר", "רב", "הונא", "שלש", "שנים", "שאמרו", "הוא", "שאכלן", "רצופות", "מאי", "קמ\"ל", "תנינא", "חזקתן", "שלש", "שנים", "מיום", "ליום", "מהו", "דתימא", "מיום", "ליום", "לאפוקי", "מקוטעות", "ולעולם", "אפילו", "מפוזרות", "קמ\"ל"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev keepsDeed (p : Person) (year : Nat) : Bool := p = «rava» && year ≤ 3
abbrev chazakah (years : Nat) (consecutive : Bool) : Bool := consecutive && decide (years ≥ 3)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 16).take 1 = ["אביי"]) else
  if p = «rav-huna» then decide ((words.drop 45).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 3).take 11 = ["שתא", "קמייתא", "מיזדהר", "איניש", "בשטריה", "תרתי", "ותלת", "מיזדהר", "טפי", "לא", "מיזדהר"]) ∧
    (keepsDeed «rava» 3 = true ∧ keepsDeed «rava» 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 47).take 6 = ["שלש", "שנים", "שאמרו", "הוא", "שאכלן", "רצופות"]) ∧
    (chazakah 3 a = a ∧ chazakah 2 a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ThreeConsecutiveYearsAndTheDeed

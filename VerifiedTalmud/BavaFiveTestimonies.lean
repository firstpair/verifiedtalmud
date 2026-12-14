import VerifiedTalmud.Catalog
/-! 8a:6–7. The total of five is written as a numeral letter in the text. The first item is refusal by minors and the rest are listed in the next paragraph. The hour is written as the numeral letter four. Assume the day is divided into twelve hours. -/
namespace Talmud.BavaFiveTestimonies
open Catalog

def paragraph6 : List String := ["דתניא", "רבי", "יהודה", "בן", "בבא", "העיד", "ה'", "דברים", "שממאנים", "את", "הקטנות"]
def paragraph7 : List String := ["ושמשיאין", "את", "האשה", "ע\"פ", "עד", "אחד", "ושנסקל", "תרנגול", "בירושלים", "על", "שהרג", "את", "הנפש", "ועל", "יין", "בן", "מ'", "יום", "שנתנסך", "ע\"ג", "המזבח", "ועל", "תמיד", "של", "שחר", "שקרב", "בד'", "שעות"]

def words : List String := paragraph6 ++ paragraph7


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-bava» then decide ((words.drop 2).take 3 = ["יהודה", "בן", "בבא"]) else
  false

theorem textualCase (first rest : Nat) :
    (inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 8).take 3 = ["שממאנים", "את", "הקטנות"]) ∧
    (first = 1 → first + rest = 5 → rest = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Nat) :
    (inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 32).take 5 = ["ועל", "תמיד", "של", "שחר", "שקרב"]) ∧
    (h = 4 → h < 12 ∧ 3 * h = 12) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BavaFiveTestimonies

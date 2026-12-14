import VerifiedTalmud.Catalog
/-! 66a:2–3. “The morrow after the day of rest” means the morrow after the first day of Passover, the fifteenth of Nisan, so the count starts on the sixteenth. “Shabbat” in the verse about Shavuot refers to a festival and its beginning; so too here. The first flag says the day is a festival, the second that it begins one. -/
namespace Talmud.CountingFromTheMorrowOfTheFestival
open Catalog

def paragraph2 : List String := ["רבי", "יוסי", "אומר", "ממחרת", "השבת", "ממחרת", "יום", "טוב", "אתה", "אומר", "ממחרת", "יו\"ט", "או", "אינו", "אלא", "ממחרת", "שבת", "בראשית", "אמרת", "וכי", "נאמר", "ממחרת", "השבת", "שבתוך", "הפסח", "והלא", "לא", "נאמר", "אלא", "ממחרת", "השבת", "דכל", "השנה", "כולה", "מלאה", "שבתות", "צא", "ובדוק", "איזו", "שבת"]
def paragraph3 : List String := ["ועוד", "נאמרה", "שבת", "למטה", "ונאמרה", "שבת", "למעלה", "מה", "להלן", "רגל", "ותחילת", "רגל", "אף", "כאן", "רגל", "ותחילת", "רגל"]

def words : List String := paragraph2 ++ paragraph3
abbrev startDay (festivalDay : Nat) : Nat := festivalDay + 1
abbrev beginsFestival (isFestival isStart : Bool) : Bool := isFestival && isStart

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 4 = ["רבי", "יוסי", "אומר", "ממחרת"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 5 = ["ממחרת", "השבת", "ממחרת", "יום", "טוב"]) ∧
    (startDay 15 = 16) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 47).take 10 = ["מה", "להלן", "רגל", "ותחילת", "רגל", "אף", "כאן", "רגל", "ותחילת", "רגל"]) ∧
    (beginsFestival true true = true ∧ beginsFestival f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.CountingFromTheMorrowOfTheFestival

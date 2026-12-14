import VerifiedTalmud.Catalog
/-! 45a:12–14. The first flag marks Jerusalem, the second exchange into a second money; in Jerusalem the money may be spent on anything the soul desires, so there it is permitted either way. The superfluous article (first flag) includes even a second money; the dispute of Rabbi Yoḥanan and Reish Lakish is then restated on other grounds. -/
namespace Talmud.SecondMoneyInJerusalem
open Catalog

def paragraph12 : List String := ["אמר", "רבא", "ירושלים", "קמותבת", "שאני", "ירושלים", "דכתיב", "ביה", "(דברים", "יד,", "כו)", "ונתתה", "הכסף", "בכל", "אשר", "תאוה", "נפשך", "בבקר", "ובצאן"]
def paragraph13 : List String := ["תא", "שמע", "הפורט", "סלע", "ממעות", "מעשר", "שני", "בית", "שמאי", "אומרים", "בכל", "הסלע", "מעות", "וב\"ה", "אומרים", "בשקל", "כסף", "בשקל", "מעות"]
def paragraph14 : List String := ["אלא", "דכולי", "עלמא", "הכסף", "כסף", "ריבה", "ואפילו", "כסף", "שני", "אלא", "אי", "איתמר", "דרבי", "יוחנן", "ור'", "שמעון", "בן", "לקיש", "הכי", "איתמר", "חד", "אמר", "מחלוקת", "בסלעין", "על", "דינרין", "דב\"ש", "סברי", "גזרינן"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev mayExchangeSecondMoney (inJerusalem secondMoney : Bool) := inJerusalem || !secondMoney
abbrev includesSecondMoney (superfluousArticle secondMoney : Bool) := superfluousArticle || !secondMoney

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "ירושלים"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 50).take 6 = ["דרבי", "יוחנן", "ור'", "שמעון", "בן", "לקיש"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 52).take 4 = ["ור'", "שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 2 = ["שאני", "ירושלים"]) ∧
    (mayExchangeSecondMoney true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 41).take 6 = ["הכסף", "כסף", "ריבה", "ואפילו", "כסף", "שני"]) ∧
    (includesSecondMoney true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SecondMoneyInJerusalem

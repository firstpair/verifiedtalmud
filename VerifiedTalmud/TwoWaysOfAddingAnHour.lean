import VerifiedTalmud.Catalog
/-! 7b:1, 7b:2. Use the rule about additional terms, including the shorter hour formula from the preceding side. Even precise wording in halves gives two ordinary terms. Distinguish a quantified duration from a new term. The subsequent discussion associates Rav’s sensitivity to extra words with Rabbi Akiva. The calculation covers the two stated formulas only. -/
namespace Talmud.TwoWaysOfAddingAnHour
open Catalog

def paragraph1 : List String := ["ואי", "תנא", "שעה", "אחת", "משום", "דלא", "נחית", "לדוקא", "אבל", "אחת", "ומחצה", "דנחית", "לדוקא", "אימא", "לא", "לימני", "תרתי", "קמשמע", "לן", "כולהו", "נזיר", "שתים:"]
def paragraph2 : List String := ["מתני׳", "הריני", "נזיר", "שלשים", "יום", "ושעה", "אחת", "נזיר", "שלשים", "ואחד", "יום", "שאין", "נזירות", "לשעות:"]
def context7ap13 : List String := ["מתני׳", "הריני", "נזיר", "ויום", "אחד", "הריני", "נזיר", "ושעה", "אחת", "הריני", "נזיר", "אחת", "ומחצה", "ה\"ז", "נזיר", "שתים:"]
def context7ap14 : List String := ["גמ׳", "למה", "לי", "למיתנא", "כל", "הני", "צריכי", "דאי", "תנא", "הריני", "נזיר", "ויום", "אחד", "הכא", "הוא", "דאמרינן", "אין", "נזירות", "ליום", "א'", "אמטו", "להכי", "קמני", "תרתין", "אבל", "הריני", "נזיר", "ושעה", "אחת", "לימני", "ל'", "ואחד", "יום", "קמ\"ל"]
def context7bp3 : List String := ["גמ׳", "אמר", "רב", "לא", "שנו", "אלא", "דאמר", "שלשים", "ואחד", "יום", "אבל", "אמר", "שלשים", "[יום]", "ויום", "אחד", "נזיר", "שתים"]
def context7bp4 : List String := ["רב", "סבר", "לה", "כרבי", "עקיבא", "דדריש", "לישנא", "יתירא"]
def words : List String := paragraph1 ++ paragraph2

def supplement (separateTerm : Bool) := 30 + if separateTerm then 30 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context7bp3.drop 1).take 4 = ["אמר", "רב", "לא", "שנו"]) else
  if p = «rabbi-akiva» then decide ((context7bp4.drop 3).take 5 = ["כרבי", "עקיבא", "דדריש", "לישנא", "יתירא"]) else
  false

theorem precision :
    ((context7ap13.drop 9).take 4 = ["הריני", "נזיר", "אחת", "ומחצה"] ∧
     (context7ap14.drop 24).take 5 = ["אבל", "הריני", "נזיר", "ושעה", "אחת"] ∧
     (words.drop 8).take 5 = ["אבל", "אחת", "ומחצה", "דנחית", "לדוקא"] ∧
     (words.drop 19).take 3 = ["כולהו", "נזיר", "שתים:"]) ∧
    (supplement true = 2 * 30 ∧ supplement true ≠ 30 + 15) := by
  refine ⟨by decide, ?_⟩
  decide

theorem hours (separate : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 25).take 8 = ["שלשים", "יום", "ושעה", "אחת", "נזיר", "שלשים", "ואחד", "יום"]) ∧
    ((supplement separate = 31 ↔ separate = false) ∧ supplement true - supplement false = 29) := by
  refine ⟨by decide, ?_⟩
  cases separate <;> decide

end Talmud.TwoWaysOfAddingAnHour

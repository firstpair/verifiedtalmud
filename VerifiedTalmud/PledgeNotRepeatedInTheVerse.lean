import VerifiedTalmud.Catalog
/-! 48a:4–5. The first flag says the case involves only money and no pulling, the second that the item was pulled. A vessel set aside for a loan, never pulled, is a case of money only. The pledge lacks pulling, so nothing passed into the borrower’s hands; this supports Reish Lakish that money does not acquire movables by Torah law. The flags are money paid and pulling. -/
namespace Talmud.PledgeNotRepeatedInTheVerse
open Catalog

def paragraph4 : List String := ["אמר", "רבא", "קרא", "ומתניתא", "מסייע", "ליה", "לריש", "לקיש", "קרא", "דכתיב", "(ויקרא", "ה,", "כא)", "וכחש", "בעמיתו", "בפקדון", "או", "בתשומת", "יד", "או", "בגזל", "או", "עשק", "את", "עמיתו", "תשומת", "יד", "אמר", "רב", "חסדא", "כגון", "שיחד", "לו", "כלי", "להלואתו", "עשק", "א\"ר", "חסדא", "כגון", "שיחד", "לו", "כלי", "לעשקו"]
def paragraph5 : List String := ["וכי", "אהדריה", "קרא", "כתיב", "(ויקרא", "ה,", "כג)", "והיה", "כי", "יחטא", "ואשם", "והשיב", "את", "הגזלה", "אשר", "גזל", "או", "את", "העושק", "אשר", "עשק", "או", "את", "הפקדון", "אשר", "הפקד", "אתו", "ואילו", "תשומת", "יד", "לא", "אהדריה", "מאי", "טעמא", "לאו", "משום", "דמחסרא", "משיכה"]

def words : List String := paragraph4 ++ paragraph5
abbrev itemReturned (moneyOnly pulled : Bool) : Bool := pulled || !moneyOnly
abbrev acquiresByTorah (paidMoney pulled : Bool) : Bool := pulled

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "קרא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 4 = ["מסייע", "ליה", "לריש", "לקיש"]) else
  if p = «rav-chisda» then decide ((words.drop 25).take 5 = ["תשומת", "יד", "אמר", "רב", "חסדא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 25).take 10 = ["תשומת", "יד", "אמר", "רב", "חסדא", "כגון", "שיחד", "לו", "כלי", "להלואתו"]) ∧
    (itemReturned true false = false ∧ itemReturned false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 70).take 5 = ["ואילו", "תשומת", "יד", "לא", "אהדריה"]) ∧
    (acquiresByTorah true false = false ∧ acquiresByTorah false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PledgeNotRepeatedInTheVerse

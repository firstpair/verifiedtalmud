import VerifiedTalmud.Catalog
/-! 27b:5–7. Rav compares the firstborn to the breast and thigh of a peace offering, which are eaten for two days and the night between them. Months are counted from the animal’s birth month, not from the calendar year, so eleven months after birth one month of its year remains and at twelve none. -/
namespace Talmud.FirstbornEatenWithinItsOwnYear
open Catalog

def paragraph5 : List String := ["דבי", "רב", "תנא", "שנה", "בשנה", "יום", "אחד", "בשנה", "זו", "ויום", "אחד", "בשנה", "זו", "לימד", "על", "הבכור", "שנאכל", "לשני", "ימים", "ולילה", "אחד"]
def paragraph6 : List String := ["דבי", "רב", "מנא", "להו", "ילפי", "מקדשים", "וקדשים", "גופייהו", "מנלן", "אמר", "רב", "אחא", "בר", "יעקב", "אמר", "קרא", "(ויקרא", "יב,", "ו)", "כבש", "בן", "שנתו", "שנתו", "שלו", "ולא", "שנה", "של", "מנין", "עולם"]
def paragraph7 : List String := ["ורב", "נאכל", "לשני", "ימים", "ולילה", "אחד", "מנא", "ליה", "נפקא", "ליה", "(במדבר", "יח,", "יח)", "מובשרם", "יהיה", "לך", "כחזה", "התנופה", "וכשוק", "הימין", "הקישו", "הכתוב", "לחזה", "ושוק", "של", "שלמים", "מה", "להלן", "שני", "ימים", "ולילה", "אחד", "אף", "כאן", "שני", "ימים", "ולילה", "אחד"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev eatingTimes (days nights : Nat) : Nat := days + nights
abbrev monthsLeft (bornMonth nowMonth : Nat) : Nat := bornMonth + 12 - nowMonth

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 30).take 5 = ["אמר", "רב", "אחא", "בר", "יעקב"]) else
  if p = «rav» then decide ((words.drop 50).take 1 = ["ורב"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     (words.drop 76).take 6 = ["מה", "להלן", "שני", "ימים", "ולילה", "אחד"]) ∧
    (eatingTimes 2 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Nat) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rav» = true ∧
     (words.drop 43).take 7 = ["שנתו", "שלו", "ולא", "שנה", "של", "מנין", "עולם"]) ∧
    (monthsLeft b (b + 11) = 1 ∧ monthsLeft b (b + 12) = 0) := by
  refine ⟨by decide, ?_⟩
  unfold monthsLeft
  omega

end Talmud.FirstbornEatenWithinItsOwnYear

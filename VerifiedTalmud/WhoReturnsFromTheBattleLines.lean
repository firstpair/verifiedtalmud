import VerifiedTalmud.Catalog
/-! 43a:5–7. Five fruit trees, even of five species, count as a vineyard; four fruit trees, or any number of barren trees, do not. The first flag marks a gatehouse, veranda or balcony; the second Rabbi Eliezer’s added case of a brick house in the Sharon. Rabbi Yehuda adds one who rebuilds a house on its old foundation. -/
namespace Talmud.WhoReturnsFromTheBattleLines
open Catalog

def paragraph5 : List String := ["(דברים", "כ,", "ו)", "ומי", "האיש", "אשר", "נטע", "כרם", "ולא", "חללו", "וגו'", "אחד", "הנוטע", "כרם", "ואחד", "הנוטע", "חמשה", "אילני", "מאכל", "ואפילו", "מחמשת", "המינין", "אחד", "הנוטע", "ואחד", "המבריך", "ואחד", "המרכיב", "ואחד", "הלוקח", "ואחד", "היורש", "ואחד", "שנתן", "לו", "מתנה"]
def paragraph6 : List String := ["(דברים", "כ,", "ז)", "ומי", "האיש", "אשר", "ארש", "אשה", "וגו'", "אחד", "המארס", "את", "הבתולה", "ואחד", "המארס", "את", "האלמנה", "אפי'", "שומרת", "יבם", "ואפי'", "שמע", "שמת", "אחיו", "במלחמה", "חוזר", "ובא", "לו", "כל", "אלו", "ואלו", "שומעין", "דברי", "כהן", "מערכי", "מלחמה", "וחוזרין", "ומספקין", "מים", "ומזון", "ומתקנין", "את", "הדרכים"]
def paragraph7 : List String := ["ואלו", "שאינן", "חוזרין", "הבונה", "בית", "שער", "אכסדרה", "ומרפסת", "הנוטע", "ארבע", "אילני", "מאכל", "וחמשה", "אילני", "סרק", "המחזיר", "את", "גרושתו", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "ממזרת", "ונתינה", "לישראל", "בת", "ישראל", "לממזר", "ולנתין", "לא", "היה", "חוזר", "רבי", "יהודה", "אומר", "אף", "הבונה", "בית", "על", "מכונו", "לא", "היה", "חוזר", "ר'", "אליעזר", "אומר", "אף", "הבונה", "בית", "לבינים", "בשרון", "לא", "היה", "חוזר"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def returnsForTrees (fruitTrees : Nat) : Bool := decide (5 ≤ fruitTrees)
abbrev returnsForHouse (gatehouse eliezerBrickSharon : Bool) := !gatehouse && !eliezerBrickSharon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 114).take 4 = ["רבי", "יהודה", "אומר", "אף"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 126).take 3 = ["אליעזר", "אומר", "אף"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 14).take 5 = ["ואחד", "הנוטע", "חמשה", "אילני", "מאכל"]) ∧
    (returnsForTrees 5 = true ∧ returnsForTrees 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 79).take 6 = ["ואלו", "שאינן", "חוזרין", "הבונה", "בית", "שער"]) ∧
    (returnsForHouse true e = false ∧ returnsForHouse false e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WhoReturnsFromTheBattleLines

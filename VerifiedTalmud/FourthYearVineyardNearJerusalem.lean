import VerifiedTalmud.Catalog
/-! 5a:8–10. The input is the distance in days of walking. Fourth-year produce within one day’s walk in every direction had to go up to Jerusalem. The first flag marks the fruit brought up, the second that it came from within a day’s walk. Ulla, or Rabba bar bar Ḥana, cites Rabbi Yoḥanan: to adorn the markets of Jerusalem with fruit. -/
namespace Talmud.FourthYearVineyardNearJerusalem
open Catalog

def paragraph8 : List String := ["(ותניא)", "כרם", "רבעי", "היה", "עולה", "לירושלים", "מהלך", "יום", "אחד", "לכל", "צד", "וזו", "היא", "תחומה", "(עלת)", "מן", "(הצפון)", "ועקרבת", "מן", "(הדרום)", "לוד", "מן", "המערב", "וירדן", "מן", "המזרח"]
def paragraph9 : List String := ["ואמר", "עולא", "ואיתימא", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "מה", "טעם", "כדי", "לעטר", "שוקי", "ירושלים", "בפירות"]
def paragraph10 : List String := ["ותניא", "כרם", "רבעי", "היה", "לו", "לר'", "אליעזר", "במזרח", "לוד", "בצד", "כפר", "טבי"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev mustBring (daysAway : Nat) : Bool := decide (daysAway ≤ 1)
abbrev marketsAdorned (fruitBrought withinDay : Bool) : Bool := fruitBrought && withinDay

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 26).take 2 = ["ואמר", "עולא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 29).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 33).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 47).take 2 = ["לר'", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 10 = ["כרם", "רבעי", "היה", "עולה", "לירושלים", "מהלך", "יום", "אחד", "לכל", "צד"]) ∧
    (mustBring 1 = true ∧ mustBring 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 37).take 5 = ["כדי", "לעטר", "שוקי", "ירושלים", "בפירות"]) ∧
    (marketsAdorned b false = false ∧ marketsAdorned true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FourthYearVineyardNearJerusalem

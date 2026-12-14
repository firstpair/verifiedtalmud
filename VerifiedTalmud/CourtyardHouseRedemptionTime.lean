import VerifiedTalmud.Catalog
/-! 33a:9–11. The number is the minimum of years before redemption: none for the house, two for the field. The three flags are consecration of the house, redemption from the Temple treasury by another person, and the Jubilee arriving in the second year. -/
namespace Talmud.CourtyardHouseRedemptionTime
open Catalog

def paragraph9 : List String := ["גמ׳", "תנו", "רבנן", "(ויקרא", "כה,", "לא)", "על", "שדה", "הארץ", "יחשב", "הקישו", "הכתוב", "לשדה", "אחוזה", "מה", "שדה", "אחוזה", "יוצא", "ביובל", "ובגרעון", "כסף", "אף", "בתי", "החצרים", "יוצאין", "ביובל", "ובגרעון", "כסף"]
def paragraph10 : List String := ["אי", "מה", "שדה", "אחוזה", "אינה", "נגאלת", "בפחות", "משתי", "שנים", "אף", "בתי", "החצרים", "אינם", "נגאלים", "פחות", "משתי", "שנים", "תלמוד", "לאמר", "(ויקרא", "כה,", "לא)", "גאולה", "תהיה", "לו", "מיד", "הואיל", "ונתת", "להם", "כח", "יפה", "שבשדות", "וכח", "שדה", "שבבתים", "יכול", "לא", "יצאו", "ביובל", "תלמוד", "לאמר", "(ויקרא", "כה,", "לא)", "וביובל", "יצא"]
def paragraph11 : List String := ["מאי", "קאמר", "אמר", "רב", "הונא", "לא", "נצרכא", "אלא", "למקדיש", "בית", "בבתי", "החצרים", "וגאלו", "אחר", "מיד", "הקדש", "ופגע", "בו", "יובל", "בשנה", "שניה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev minYears (courtyardHouse : Bool) : Nat := if courtyardHouse then 0 else 2
abbrev hunaCase (consecrated redeemedByAnother jubileeInSecondYear : Bool) := consecrated && redeemedByAnother && jubileeInSecondYear

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 78).take 1 = ["הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 50).take 4 = ["גאולה", "תהיה", "לו", "מיד"]) ∧
    (minYears true = 0 ∧ minYears false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c r j : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 82).take 8 = ["למקדיש", "בית", "בבתי", "החצרים", "וגאלו", "אחר", "מיד", "הקדש"]) ∧
    (hunaCase c r j = true ↔ (c = true ∧ r = true ∧ j = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> cases j <;> decide

end Talmud.CourtyardHouseRedemptionTime

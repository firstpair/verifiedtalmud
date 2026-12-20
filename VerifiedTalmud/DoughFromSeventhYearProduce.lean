import VerifiedTalmud.Catalog
/-! 12b:9. The objection treats possible burning if the portion becomes impure as grounds to exempt. The cited mishna requires separation. A rule based on primary purpose and a rule excluding all possible burning differ for edible dough exactly where burning remains possible. The answer invokes the generational wording for ḥalla. In the subsequent distinction, the portion is intended for eating whereas the relevant sacrificial parts are destined for burning. Test the resulting requirement before separation. -/
namespace Talmud.DoughFromSeventhYearProduce
open Catalog

def words : List String := ["מיתיבי", "האוכל", "מעיסת", "שביעית", "עד", "שלא", "הורמה", "חלתה", "חייב", "מיתה"]
def context12bp7 : List String := ["ואמר", "רב", "חסדא", "בהמת", "שביעית", "פטורה", "מן", "הבכורה", "וחייבת", "במתנות"]
def context12bp8 : List String := ["פטורה", "מן", "הבכורה", "לאכלה", "אמר", "רחמנא", "ולא", "לשריפה", "וחייבת", "במתנות", "דלאכלה", "קרינא", "בה"]
def context12bp10 : List String := ["ואמאי", "כיון", "דאילו", "מטמיא", "בת", "שריפה", "היא", "לאכלה", "אמר", "רחמנא", "ולא", "לשריפה"]
def context12bp11 : List String := ["שאני", "הכא", "דכתיב", "לדורותיכם"]
def context12bp13 : List String := ["ולגמר", "מינה", "התם", "עיקר", "לאכילה", "הכא", "עיקר", "לשריפה:"]


def liable (primarilyFood _mightBurn : Bool) := primarilyFood
def prematurelyEaten (duty separated : Bool) := duty && !separated

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context12bp7.drop 0).take 3 = ["ואמר", "רב", "חסדא"]) else
  false

theorem challenge (risk : Bool) :
    (inPassage «rav-chisda» = true ∧
     (context12bp8.drop 3).take 5 = ["לאכלה", "אמר", "רחמנא", "ולא", "לשריפה"] ∧
     (context12bp10.drop 2).take 5 = ["דאילו", "מטמיא", "בת", "שריפה", "היא"] ∧
     (words.drop 1).take 9 = ["האוכל", "מעיסת", "שביעית", "עד", "שלא", "הורמה", "חלתה", "חייב", "מיתה"]) ∧
    (liable true risk ≠ !risk ↔ risk = true) := by
  refine ⟨by decide, ?_⟩
  cases risk <;> decide

theorem reply (risk : Bool) :
    (inPassage «rav-chisda» = true ∧
     (context12bp11.drop 0).take 4 = ["שאני", "הכא", "דכתיב", "לדורותיכם"] ∧
     (context12bp13.drop 2).take 6 = ["התם", "עיקר", "לאכילה", "הכא", "עיקר", "לשריפה:"] ∧
     (words.drop 4).take 4 = ["עד", "שלא", "הורמה", "חלתה"]) ∧
    (prematurelyEaten (liable true risk) false = true ∧ prematurelyEaten (liable false risk) false = false ∧ prematurelyEaten (liable true risk) true = false) := by
  refine ⟨by decide, ?_⟩
  cases risk <;> decide

end Talmud.DoughFromSeventhYearProduce

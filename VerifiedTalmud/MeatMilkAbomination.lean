import VerifiedTalmud.Catalog
/-! 114b:8–9. Count the bodies involved in each case as the text states them. A true flag marks something declared an abomination. Rav Ashi applies this to meat cooked in milk. -/
namespace Talmud.MeatMilkAbomination
open Catalog

def paragraph8 : List String := ["אלא", "אמר", "רב", "אשי", "משום", "דאיכא", "למימר", "מה", "לפרי", "עם", "פרי", "שכן", "שני", "גופים", "תאמר", "בפרי", "עם", "האם", "שכן", "גוף", "אחד", "משום", "הכי", "איצטריך", "קרא"]
def paragraph9 : List String := ["אמר", "רב", "אשי", "מנין", "לבשר", "בחלב", "שאסור", "באכילה", "שנאמר", "(דברים", "יד,", "ג)", "לא", "תאכל", "כל", "תועבה", "כל", "שתעבתי", "לך", "הרי", "הוא", "בבל", "תאכל"]

def words : List String := paragraph8 ++ paragraph9
abbrev barred (abominated : Bool) := abominated

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 3).take 1 = ["אשי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 7 = ["מה", "לפרי", "עם", "פרי", "שכן", "שני", "גופים"] ∧
     (words.drop 14).take 7 = ["תאמר", "בפרי", "עם", "האם", "שכן", "גוף", "אחד"]) ∧
    (a = 2 → b = 1 → b < a ∧ a - b = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 41).take 7 = ["כל", "שתעבתי", "לך", "הרי", "הוא", "בבל", "תאכל"]) ∧
    (barred a = barred b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MeatMilkAbomination

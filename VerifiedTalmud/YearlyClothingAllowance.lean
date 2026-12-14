import VerifiedTalmud.Catalog
/-! 64b:4–5. Take fifty zuz as the yearly amount stated in the Mishnah. Assume one ma’a each week, the reading taken here of the weekly provision. -/
namespace Talmud.YearlyClothingAllowance
open Catalog

def paragraph4 : List String := ["ונותן", "לה", "מטה", "מפץ", "ומחצלת", "ונותן", "לה", "כפה", "לראשה", "וחגור", "למתניה", "ומנעלים", "ממועד", "למועד", "וכלים", "של", "חמשים", "זוז", "משנה", "לשנה", "ואין", "נותנין", "לה", "לא", "חדשים", "בימות", "החמה", "ולא", "שחקים", "בימות", "הגשמים", "אלא", "נותן", "לה", "כלים", "של", "חמשים", "זוז", "בימות", "הגשמים", "והיא", "מתכסה", "בבלאותיהן", "בימות", "החמה", "והשחקים", "שלה"]
def paragraph5 : List String := ["נותן", "לה", "מעה", "כסף", "לצורכה", "ואוכלת", "עמו", "מלילי", "שבת", "ללילי", "שבת", "ואם", "אין", "נותן", "לה", "מעה", "כסף", "לצורכה", "מעשה", "ידיה", "שלה"]

def words : List String := paragraph4 ++ paragraph5


theorem textualCase (c : Nat) :
    ((words.drop 14).take 6 = ["וכלים", "של", "חמשים", "זוז", "משנה", "לשנה"]) ∧
    (c = 50 → c + c = 100) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w : Nat) :
    ((words.drop 47).take 5 = ["נותן", "לה", "מעה", "כסף", "לצורכה"] ∧
     (words.drop 54).take 4 = ["מלילי", "שבת", "ללילי", "שבת"]) ∧
    (w = 1 → 4 * w = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.YearlyClothingAllowance

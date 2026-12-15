import VerifiedTalmud.Catalog
/-! 8b:6–8. False marks year without explicit months in the comparison. Tishrei has that form while the Nisan verse expressly mentions months. The subsequent objection contrasts two dates within that same month. Count elapsed days between them without deciding when each effect begins. -/
namespace Talmud.TheUnaccompaniedYearAnalogy
open Catalog

def paragraph6 : List String := ["ולשמיטין:", "מנלן", "דכתיב", "(ויקרא", "כה,", "ד)", "ובשנה", "השביעית", "שבת", "שבתון", "יהיה", "לארץ", "וגמר", "שנה", "שנה", "מתשרי", "דכתיב", "(דברים", "יא,", "יב)", "מראשית", "השנה"]
def paragraph7 : List String := ["ולגמור", "שנה", "שנה", "מניסן", "דכתיב", "(שמות", "יב,", "ב)", "ראשון", "הוא", "לכם", "לחדשי", "השנה", "דנין", "שנה", "שאין", "עמה", "חדשים", "משנה", "שאין", "עמה", "חדשים", "ואין", "דנין", "שנה", "שאין", "עמה", "חדשים", "משנה", "שיש", "עמה", "חדשים:"]
def paragraph8 : List String := ["וליובלות:", "יובלות", "באחד", "בתשרי", "הוא", "יובלות", "בי'", "בתשרי", "הוא", "דכתיב", "(ויקרא", "כה,", "ט)", "ביום", "הכפורים", "תעבירו", "שופר"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev matchesYear (targetMonths sourceMonths : Bool) := targetMonths = sourceMonths

theorem textualCase  :
    ((words.drop 12).take 4 = ["וגמר", "שנה", "שנה", "מתשרי"] ∧
     (words.drop 22).take 4 = ["ולגמור", "שנה", "שנה", "מניסן"] ∧
     (words.drop 35).take 9 = ["דנין", "שנה", "שאין", "עמה", "חדשים", "משנה", "שאין", "עמה", "חדשים"]) ∧
    (matchesYear false false ∧ ¬ matchesYear false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 55).take 8 = ["יובלות", "באחד", "בתשרי", "הוא", "יובלות", "בי'", "בתשרי", "הוא"] ∧
     (words.drop 67).take 4 = ["ביום", "הכפורים", "תעבירו", "שופר"]) ∧
    ((10 : Nat) - 1 = 9 ∧ ∃ a b : Nat, a ≠ b ∧ a = 1 ∧ b = 10) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,1,10,by decide⟩

end Talmud.TheUnaccompaniedYearAnalogy

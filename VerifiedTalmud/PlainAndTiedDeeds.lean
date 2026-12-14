import VerifiedTalmud.Catalog
/-! 160b:3–5. Count the plain deed, the tied deed and the plain part of a tied deed. Two witnesses for the plain deed and three for the tied one. -/
namespace Talmud.PlainAndTiedDeeds
open Catalog

def paragraph3 : List String := ["רפרם", "אמר", "מהכא", "(ירמיהו", "לב,", "יא)", "ואקח", "את", "ספר", "המקנה", "את", "החתום", "המצוה", "והחקים", "ואת", "הגלוי", "ואקח", "את", "ספר", "המקנה", "זה", "פשוט", "את", "החתום", "זה", "מקושר", "ואת", "הגלוי", "זה", "פשוט", "שבמקושר"]
def paragraph4 : List String := ["המצוה", "והחקים", "אלו", "דברים", "שבין", "פשוט", "למקושר", "הא", "כיצד", "זה", "עדיו", "שנים", "וזה", "עדיו", "שלשה", "זה", "עדיו", "מתוכו", "וזה", "עדיו", "מאחוריו"]
def paragraph5 : List String := ["ואיפוך", "אנא", "מתוך", "שנתרבה", "בקשריו", "נתרבה", "בעדיו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5


theorem textualCase (a b c : Nat) :
    ((words.drop 20).take 2 = ["זה", "פשוט"] ∧
     (words.drop 24).take 2 = ["זה", "מקושר"] ∧
     (words.drop 28).take 3 = ["זה", "פשוט", "שבמקושר"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p t : Nat) :
    ((words.drop 40).take 6 = ["זה", "עדיו", "שנים", "וזה", "עדיו", "שלשה"]) ∧
    (p = 2 → t = 3 → t - p = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PlainAndTiedDeeds

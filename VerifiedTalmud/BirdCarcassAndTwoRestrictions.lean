import VerifiedTalmud.Catalog
/-! 7b:2–4. Model the bird carcass as imparting impurity by eating alone. The first restriction would exclude this route. In this derivation the second limitation restores the excluded route while retaining every touch case. -/
namespace Talmud.BirdCarcassAndTwoRestrictions
open Catalog

def paragraph2 : List String := ["ואלא", "בה", "למה", "לי"]
def paragraph3 : List String := ["לרבות", "נבלת", "עוף", "טהור"]
def paragraph4 : List String := ["הא", "אמרת", "בה", "מיעוטא", "הוא", "משום", "דמיעוטא", "הוא", "אייתר", "כתיב", "(ויקרא", "ה,", "ג)", "או", "כי", "יגע", "דבר", "נגיעה", "אין", "דלאו", "בר", "נגיעה", "לא", "וכתיב", "בה", "מיעוטא", "הוה", "מיעוט", "אחר", "מיעוט", "ואין", "מיעוט", "אחר", "מיעוט", "אלא", "לרבו':"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev scope130 (touchable : Bool) (restrictions : Nat) := touchable || restrictions == 2

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואלא", "בה", "למה", "לי"] ∧
     (words.drop 4).take 4 = ["לרבות", "נבלת", "עוף", "טהור"]) ∧
    (scope130 false 1 = false ∧ scope130 false 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    ((words.drop 24).take 7 = ["דבר", "נגיעה", "אין", "דלאו", "בר", "נגיעה", "לא"] ∧
     (words.drop 34).take 4 = ["הוה", "מיעוט", "אחר", "מיעוט"]) ∧
    (scope130 t 1 = t ∧ scope130 t 2 = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.BirdCarcassAndTwoRestrictions

import VerifiedTalmud.Catalog
/-! 9b:3–4. Assume enough of the remainder survives to raise the dispute. The stricter reading requires continuing completeness. The other tests the time the handful was removed. Compare two histories with the same initial condition. On the second reading the later change cannot alter the completeness test. -/
namespace Talmud.WhenTheMealOfferingMustBeWhole
open Catalog

def paragraph3 : List String := ["ומאן", "דפסל", "שאני", "הכא", "דאמר", "קרא", "(ויקרא", "ו,", "ג)", "והרים", "הכהן", "מן", "המנחה", "את", "אזכרתה", "והקטיר", "המזבחה", "המנחה", "עד", "דאיתא", "לכולה", "מנחה", "לא", "יקטיר"]
def paragraph4 : List String := ["ואידך", "מן", "המנחה", "מנחה", "שהיתה", "כבר", "(שלימה", "בשעת", "קמיצה", "יקטיר", "אע\"ג", "דהשתא", "אינה", "שלימה)"]

def words : List String := paragraph3 ++ paragraph4
abbrev readings178 (wholeThen wholeNow : Bool) := (wholeThen && wholeNow, wholeThen)

theorem textualCase (t n : Bool) :
    ((words.drop 17).take 7 = ["המנחה", "עד", "דאיתא", "לכולה", "מנחה", "לא", "יקטיר"] ∧
     (words.drop 24).take 6 = ["ואידך", "מן", "המנחה", "מנחה", "שהיתה", "כבר"]) ∧
    ((readings178 t n).1 ≠ (readings178 t n).2 ↔ t = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases n <;> decide

theorem consequence (t : Bool) :
    ((words.drop 27).take 11 = ["מנחה", "שהיתה", "כבר", "(שלימה", "בשעת", "קמיצה", "יקטיר", "אע\"ג", "דהשתא", "אינה", "שלימה)"]) ∧
    ((readings178 t true).2 = (readings178 t false).2 ∧ (readings178 t false).2 = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhenTheMealOfferingMustBeWhole

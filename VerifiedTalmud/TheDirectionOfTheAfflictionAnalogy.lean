import VerifiedTalmud.Catalog
/-! 81a:16–17. In this comparison labor admits Temple service exceptions. Test the proposed severity ordering on that dimension alone, first from affliction and then from labor. Once punishment follows independently, the repeated penalty is available for the verbal analogy conveying the warning. Fix the source warning and the common penalty. -/
namespace Talmud.TheDirectionOfTheAfflictionAnalogy
open Catalog

def paragraph16 : List String := ["איכא", "למיפרך", "מה", "לעינוי", "שלא", "הותר", "מכללו", "תאמר", "במלאכה", "שהותרה", "מכללה"]
def paragraph17 : List String := ["אלא", "לא", "יאמר", "עונש", "בעינוי", "דגמר", "ממלאכה", "מה", "מלאכה", "שהותרה", "מכללה", "ענוש", "כרת", "עינוי", "שלא", "הותר", "מכללו", "לא", "כל", "שכן", "למה", "נאמר", "מופנה", "להקיש", "ולדון", "ממנה", "גזירה", "שוה", "נאמר", "עונש", "בעינוי", "ונאמר", "עונש", "במלאכה", "מה", "מלאכה", "ענש", "והזהיר", "אף", "עינוי", "ענש", "והזהיר"]

def words : List String := paragraph16 ++ paragraph17
abbrev transfers1325 (sourceException targetException : Bool) := targetException = true → sourceException = true
abbrev warning1325 (sourceWarned samePenalty freeText : Bool) := sourceWarned && samePenalty && freeText

theorem textualCase  :
    ((words.drop 2).take 9 = ["מה", "לעינוי", "שלא", "הותר", "מכללו", "תאמר", "במלאכה", "שהותרה", "מכללה"] ∧
     (words.drop 18).take 13 = ["מה", "מלאכה", "שהותרה", "מכללה", "ענוש", "כרת", "עינוי", "שלא", "הותר", "מכללו", "לא", "כל", "שכן"]) ∧
    (¬ transfers1325 false true ∧ transfers1325 true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (free : Bool) :
    ((words.drop 33).take 6 = ["מופנה", "להקיש", "ולדון", "ממנה", "גזירה", "שוה"] ∧
     (words.drop 45).take 8 = ["מה", "מלאכה", "ענש", "והזהיר", "אף", "עינוי", "ענש", "והזהיר"]) ∧
    (warning1325 true true free = true ↔ free = true) := by
  refine ⟨by decide, ?_⟩
  cases free <;> decide

end Talmud.TheDirectionOfTheAfflictionAnalogy

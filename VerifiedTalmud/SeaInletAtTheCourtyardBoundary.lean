import VerifiedTalmud.Catalog
/-! 12a:23–24. Measure breach width in cubits and partition height in handbreadths. Fix the other courtyard conditions. Limit this boundary test to drawing water. The inference about carrying in the courtyard is challenged separately. -/
namespace Talmud.SeaInletAtTheCourtyardBoundary
open Catalog

def paragraph23 : List String := ["תנו", "רבנן", "לשון", "ים", "הנכנס", "לחצר", "אין", "ממלאין", "הימנו", "בשבת", "אלא", "אם", "כן", "יש", "לו", "מחיצה", "גבוה", "י'", "טפחים", "בד\"א", "שפירצתו", "ביותר", "מעשרה", "אבל", "עשרה", "אין", "צריך", "כלום"]
def paragraph24 : List String := ["ממלא", "הוא", "דלא", "ממלאינן", "הא", "טלטולי", "מטלטלינן", "והא", "נפרצה", "חצר", "במלואה", "למקום", "האסור", "לה"]

def words : List String := paragraph23 ++ paragraph24
abbrev drawWater (breach height : Nat) := breach ≤ 10 ∨ 10 ≤ height

theorem textualCase (w : Nat) :
    ((words.drop 6).take 13 = ["אין", "ממלאין", "הימנו", "בשבת", "אלא", "אם", "כן", "יש", "לו", "מחיצה", "גבוה", "י'", "טפחים"] ∧
     (words.drop 23).take 5 = ["אבל", "עשרה", "אין", "צריך", "כלום"]) ∧
    (¬ drawWater w 9 ∧ drawWater w 10 ↔ 10 < w) := by
  refine ⟨by decide, ?_⟩
  unfold drawWater
  omega

theorem consequence (w h : Nat) :
    ((words.drop 20).take 3 = ["שפירצתו", "ביותר", "מעשרה"] ∧
     (words.drop 28).take 7 = ["ממלא", "הוא", "דלא", "ממלאינן", "הא", "טלטולי", "מטלטלינן"]) ∧
    (drawWater w h ∧ ¬ drawWater (w+1) h ↔ w = 10 ∧ h < 10) := by
  refine ⟨by decide, ?_⟩
  unfold drawWater
  omega

end Talmud.SeaInletAtTheCourtyardBoundary

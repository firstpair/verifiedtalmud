import VerifiedTalmud.Catalog
/-! 61a:2–3. Positions: 0 inner, 1 middle, 2 outer. Blood under the middle woman renders all three impure; under the inner, the two inner; under the outer, the two outer (they entered by the foot of the bed). The number counts the women who examined themselves and were found pure. One found pure leaves two impure, two leave one; if all three are found pure, all are impure. -/
namespace Talmud.BloodBeneathTheMiddleWoman
open Catalog

def paragraph2 : List String := ["מתני׳", "שלש", "נשים", "שהיו", "ישנות", "במטה", "אחת", "ונמצא", "דם", "תחת", "האמצעית", "כולן", "טמאות", "תחת", "הפנימית", "שתים", "הפנימיות", "טמאות", "והחיצונה", "טהורה", "תחת", "החיצונה", "שתים", "החיצונות", "טמאות", "והפנימית", "טהורה"]
def paragraph3 : List String := ["אימתי", "בזמן", "שעברו", "דרך", "מרגלות", "המטה", "אבל", "אם", "עברו", "דרך", "עליה", "כולן", "טמאות", "בדקה", "אחת", "מהן", "ונמצאת", "טהורה", "היא", "טהורה", "ושתים", "טמאות", "בדקו", "שתים", "ומצאו", "טהורות", "הן", "טהורות", "ושלישית", "טמאה", "שלשתן", "ומצאו", "טהורות", "כולן", "טמאות"]

def words : List String := paragraph2 ++ paragraph3
abbrev impure (pos blood : Nat) : Bool := blood == 1 || pos == blood || pos == 1
abbrev impureCount (examinedPure : Nat) : Nat := if examinedPure = 3 then 3 else 3 - examinedPure

theorem textualCase  :
    ((words.drop 7).take 6 = ["ונמצא", "דם", "תחת", "האמצעית", "כולן", "טמאות"]) ∧
    (impure 0 1 = true ∧ impure 2 1 = true ∧ impure 2 0 = false ∧ impure 1 0 = true ∧ impure 0 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 40).take 9 = ["בדקה", "אחת", "מהן", "ונמצאת", "טהורה", "היא", "טהורה", "ושתים", "טמאות"]) ∧
    (impureCount 1 = 2 ∧ impureCount 2 = 1 ∧ impureCount 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodBeneathTheMiddleWoman

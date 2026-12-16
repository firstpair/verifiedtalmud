import VerifiedTalmud.Catalog
/-! 60a:5–6. With no corpse impurity, the birds fulfill the obligation, the doubtful bird sin offering goes to burial, and the burnt offering is voluntary. Isolate the razor restriction for an ordinary thirty-day term. The unconfirmed branch prevents relying on the seven-day schedule. -/
namespace Talmud.FirstShavingUnderUncertainDiagnosis
open Catalog

def paragraph5 : List String := ["אמרת", "תגלחת", "ראשון", "מביא", "וכו'", "ממה", "נפשך", "שפיר", "קמייתי", "דאי", "ודאי", "מצורע", "הוא", "ולאו", "טמא", "הוא", "ציפורין", "חובתו", "וחטאת", "העוף", "ספק", "אזלא", "לקבורה", "ועולה", "הויא", "נדבה"]
def paragraph6 : List String := ["ולגלחו", "תוך", "שבעה", "אי", "אפשר", "דדילמא", "לאו", "מוחלט", "הוא", "ורחמנא", "אמר", "(במדבר", "ו,", "ה)", "תער", "לא", "יעבור", "על", "ראשו", "עד", "מלאת"]

def words : List String := paragraph5 ++ paragraph6
abbrev dispositions132 := paragraph5.drop 16
abbrev safe132 (confirmed : Bool) (day : Nat) := confirmed = true ∨ 30 ≤ day

theorem textualCase  :
    ((words.drop 10).take 6 = ["ודאי", "מצורע", "הוא", "ולאו", "טמא", "הוא"] ∧
     (words.drop 16).take 10 = ["ציפורין", "חובתו", "וחטאת", "העוף", "ספק", "אזלא", "לקבורה", "ועולה", "הויא", "נדבה"]) ∧
    (dispositions132 = ["ציפורין","חובתו","וחטאת","העוף","ספק","אזלא","לקבורה","ועולה","הויא","נדבה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    ((words.drop 26).take 5 = ["ולגלחו", "תוך", "שבעה", "אי", "אפשר"] ∧
     (words.drop 40).take 7 = ["תער", "לא", "יעבור", "על", "ראשו", "עד", "מלאת"]) ∧
    ((safe132 true d ∧ safe132 false d) ↔ 30 ≤ d) := by
  refine ⟨by decide, ?_⟩
  simp [safe132]

end Talmud.FirstShavingUnderUncertainDiagnosis

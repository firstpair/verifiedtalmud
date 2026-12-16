import VerifiedTalmud.Catalog
/-! 50a:7. Use whole years and the literal after twelve boundary. The first reconciliation separates two intensities within the reported teaching. The alternative assigns the earlier threshold to Scripture and the later one to Mishnah. The same thresholds now distinguish subjects. -/
namespace Talmud.TwoWaysToReconcileTheTeachingAges
open Catalog

def words : List String := ["אין", "ספי", "ליה", "כתורא", "מיהו", "אינו", "יורד", "עמו", "לחייו", "עד", "לאחר", "שתים", "עשרה", "שנה", "ואב\"א", "לא", "קשיא", "הא", "למקרא", "הא", "למשנה"]

abbrev stages650 (age : Nat) := (6 ≤ age,12 < age)
abbrev subject650 (scripture : Bool) (age : Nat) := if scripture then 6 ≤ age else 12 < age

theorem textualCase (n : Nat) :
    ((words.drop 0).take 14 = ["אין", "ספי", "ליה", "כתורא", "מיהו", "אינו", "יורד", "עמו", "לחייו", "עד", "לאחר", "שתים", "עשרה", "שנה"]) ∧
    (((stages650 n).1 ∧ ¬ (stages650 n).2) ↔ 6 ≤ n ∧ n ≤ 12) := by
  refine ⟨by decide, ?_⟩
  simp

theorem consequence (n : Nat) :
    ((words.drop 17).take 4 = ["הא", "למקרא", "הא", "למשנה"]) ∧
    ((subject650 false n → subject650 true n) ∧ (subject650 true n ↔ (stages650 n).1)) := by
  refine ⟨by decide, ?_⟩
  simp [subject650] <;> omega

end Talmud.TwoWaysToReconcileTheTeachingAges

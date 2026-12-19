import VerifiedTalmud.Catalog
/-! 30a:5–7. Treat slaughter, blood, the inner altar and the lamp as four assignments before counting the carriers in this lottery. Work back from the stated enumeration of thirteen. Pair head with right leg, the two forelegs together, tail with left leg, breast with neck, and the two flanks together. Entrails make the sixth meat load. Flour, cakes and wine each have a carrier. -/
namespace Talmud.ThirteenTasksAtTheRamp
open Catalog

def paragraph5 : List String := ["מתני׳", "אמר", "להן", "הממונה", "בואו", "והפיסו", "מי", "השוחט", "ומי", "הזורק", "מי", "מדשן", "מזבח", "הפנימי", "מי", "מדשן", "את", "המנורה", "מי", "מעלה", "אברים", "לכבש"]
def paragraph6 : List String := ["הראש", "והרגל", "של", "ימין", "ושתי", "הידים", "העוקץ", "והרגל", "של", "שמאל", "החזה", "והגרה", "ושתי", "דפנות", "הקרביים", "והסולת", "והחביתין", "והיין"]
def paragraph7 : List String := ["הפיסו", "זכה", "מי", "שזכה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def tasks (service meat additions : Nat) := service + meat + additions
def grouped (pairs singles : Nat) := (pairs+singles, 2*pairs+singles)

theorem textualCase (m a : Nat) :
    ((words.drop 4).take 2 = ["בואו", "והפיסו"] ∧
     (words.drop 6).take 4 = ["מי", "השוחט", "ומי", "הזורק"] ∧
     (words.drop 10).take 8 = ["מי", "מדשן", "מזבח", "הפנימי", "מי", "מדשן", "את", "המנורה"] ∧
     (words.drop 18).take 4 = ["מי", "מעלה", "אברים", "לכבש"]) ∧
    (tasks 4 m a = 13 → m + a = 9) := by
  refine ⟨by decide, ?_⟩
  unfold tasks
  omega

theorem consequence  :
    ((words.drop 22).take 4 = ["הראש", "והרגל", "של", "ימין"] ∧
     (words.drop 32).take 5 = ["החזה", "והגרה", "ושתי", "דפנות", "הקרביים"] ∧
     (words.drop 37).take 3 = ["והסולת", "והחביתין", "והיין"] ∧
     (words.drop 41).take 3 = ["זכה", "מי", "שזכה"]) ∧
    (grouped 5 1 = (6, 11) ∧ tasks 4 (grouped 5 1).1 3 = 13) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirteenTasksAtTheRamp

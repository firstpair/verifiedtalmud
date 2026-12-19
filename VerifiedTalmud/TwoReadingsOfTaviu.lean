import VerifiedTalmud.Catalog
/-! 83b:17–18. Hold the analogy to other leavened offerings fixed. The argument assigns the additional plural ending the further role of admitting grain from storage for the two loaves. Take fresh grain as preferred and old grain as a fallback. The distinction matters precisely when the grain comes from the older crop. -/
namespace Talmud.TwoReadingsOfTaviu
open Catalog

def paragraph17 : List String := ["והאי", "מיבעי", "ליה", "שכל", "שאתה", "מביא", "ממקום", "אחר", "הרי", "הוא", "כזה", "אם", "כן", "ליכתוב", "קרא", "תביא", "מאי", "תביאו", "שמע", "מינה", "תרתי"]
def paragraph18 : List String := ["והכתיב", "(ויקרא", "כג,", "י)", "ראשית", "למצוה"]

def words : List String := paragraph17 ++ paragraph18
def context83bp16 : List String := ["הא", "אפיקתיה", "אמר", "קרא", "תביאו", "ואפילו", "מן", "העלייה"]
def supports (plural : Bool) := (true, plural)
def preferred (fresh : Bool) := fresh
def acceptable (oldAllowed fresh : Bool) := fresh || oldAllowed

theorem textualCase (plural : Bool) :
    ((words.drop 3).take 8 = ["שכל", "שאתה", "מביא", "ממקום", "אחר", "הרי", "הוא", "כזה"] ∧
     (words.drop 13).take 8 = ["ליכתוב", "קרא", "תביא", "מאי", "תביאו", "שמע", "מינה", "תרתי"]) ∧
    (((context83bp16.drop 4).take 4 = ["תביאו", "ואפילו", "מן", "העלייה"]) ∧ ((supports plural).1 = true ∧ ((supports plural).2 = true ↔ plural = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases plural <;> decide

theorem consequence (fresh : Bool) :
    ((words.drop 21).take 1 = ["והכתיב"] ∧
     (words.drop 25).take 2 = ["ראשית", "למצוה"]) ∧
    (((context83bp16.drop 4).take 4 = ["תביאו", "ואפילו", "מן", "העלייה"]) ∧ (acceptable true fresh ≠ preferred fresh ↔ fresh = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases fresh <;> decide

end Talmud.TwoReadingsOfTaviu

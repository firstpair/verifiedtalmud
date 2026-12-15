import VerifiedTalmud.Catalog
/-! 75a:16–17. Track explicit exceptions to these generalizations only. No other requirements are inferred. The oven-baked offering is singled out in the pouring argument. Test membership in the two lists. -/
namespace Talmud.BreakingAndPouringHaveDifferentExceptions
open Catalog

def paragraph16 : List String := ["תנו", "רבנן", "(ויקרא", "ב,", "ו)", "פתות", "אותה", "פתים", "מנחה", "לרבות", "כל", "המנחות", "לפתיתה", "יכול", "שאני", "מרבה", "אף", "שתי", "הלחם", "ולחם", "הפנים", "תלמוד", "לאמר", "אותה"]
def paragraph17 : List String := ["(ויקרא", "ב,", "ו)", "ויצקת", "שמן", "מנחה", "לרבות", "כל", "המנחות", "ליציקה", "יכול", "שאני", "מרבה", "אף", "מנחת", "מאפה", "תלמוד", "לומר", "עליה", "שמן"]

def words : List String := paragraph16 ++ paragraph17
inductive Item where | twoLoaves | showbread | oven | pan deriving DecidableEq
abbrev breakException (i : Item) := i = .twoLoaves ∨ i = .showbread
abbrev pourException (i : Item) := i = .oven

theorem textualCase  :
    ((words.drop 13).take 11 = ["יכול", "שאני", "מרבה", "אף", "שתי", "הלחם", "ולחם", "הפנים", "תלמוד", "לאמר", "אותה"]) ∧
    (breakException .twoLoaves ∧ breakException .showbread ∧ ¬ breakException .pan) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Item) :
    ((words.drop 34).take 10 = ["יכול", "שאני", "מרבה", "אף", "מנחת", "מאפה", "תלמוד", "לומר", "עליה", "שמן"]) ∧
    (pourException i → ¬ breakException i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.BreakingAndPouringHaveDifferentExceptions

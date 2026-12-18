import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 28b:23–25. The first flag marks that the two widows are sisters, the second that they fall before the same yavam at once and so would become rivals; both together exempt them. The mishna repeats the case to rule out a decree: once the other sister is forbidden as a relative she never falls to him, so her sister is permitted; the second flag marks the stricter view of the two-sister rule, which does not change the result. -/
namespace Talmud.SistersExemptFromBothRites
open Catalog

def paragraph23 : List String := ["גמ׳", "תניא", "ר\"ש", "פוטר", "בשתיהן", "מן", "החליצה", "ומן", "הייבום", "שנאמר", "(ויקרא", "יח,", "יח)", "ואשה", "אל", "אחותה", "לא", "תקח", "לצרור", "בשעה", "שנעשו", "צרות", "זו", "לזו", "לא", "יהא", "לך", "ליקוחין", "אפי'", "באחת", "מהן:"]
def paragraph24 : List String := ["היתה", "אחת", "מהן", "כו':", "הא", "תו", "למה", "לי", "היינו", "הך"]
def paragraph25 : List String := ["לר\"ש", "איצטריך", "סד\"א", "הואיל", "ואמר", "ר\"ש", "שתי", "אחיות", "לא", "חולצות", "ולא", "מתייבמות", "לגזור", "משום", "ב'", "אחיות", "דעלמא", "קמשמע", "לן:"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
abbrev exemptBoth (sisters fallTogether : Bool) := sisters && fallTogether
abbrev sisterPermitted (otherForbiddenRelative _shimonView : Bool) := otherForbiddenRelative


def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((paragraph23.drop 2).take 2 = ["ר\"ש", "פוטר"]) else
  false

theorem textualCase (f : Bool) :
    (participant «shimon-bar-yochai» = true) ∧
    (((words.drop 3).take 6 = ["פוטר", "בשתיהן", "מן", "החליצה", "ומן", "הייבום"]) ∧
    (exemptBoth true f = f)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (v : Bool) :
    (participant «shimon-bar-yochai» = true) ∧
    (((words.drop 47).take 6 = ["שתי", "אחיות", "לא", "חולצות", "ולא", "מתייבמות"]) ∧
    (sisterPermitted true v = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SistersExemptFromBothRites

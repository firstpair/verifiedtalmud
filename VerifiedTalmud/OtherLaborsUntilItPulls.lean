import VerifiedTalmud.Catalog
/-! 46a:12–14. The first flag marks a yoke, the second another labor, the third that the animal actually pulled. By the verbal analogy of “yoke”, other labors disqualify the red heifer as they do the heifer whose neck is broken. By the same analogy, just as there other labors disqualify only once the heifer pulls, so here; labor without pulling does not disqualify. -/
namespace Talmud.OtherLaborsUntilItPulls
open Catalog

def paragraph12 : List String := ["ואם", "נפשך", "לומר", "נאמר", "כאן", "עול", "ונאמר", "להלן", "עול", "מה", "להלן", "שאר", "עבודות", "פוסלות", "בה", "אף", "כאן", "שאר", "עבודות", "פוסלות"]
def paragraph13 : List String := ["מאי", "אם", "נפשך", "לומר", "וכי", "תימא", "איכא", "למיפרך", "מה", "לעגלה", "שכן", "שנים", "פוסלות", "בה", "אי", "נמי", "קדשים", "יוכיחו", "שמום", "פוסל", "בהן", "ואין", "עבודה", "פוסלת", "בהן"]
def paragraph14 : List String := ["נאמר", "כאן", "עול", "ונאמר", "להלן", "עול", "מה", "להלן", "שאר", "עבודות", "אף", "כאן", "שאר", "עבודות", "וממקום", "שבאתה", "מה", "להלן", "עד", "שתמשוך", "אף", "כאן", "עד", "שתמשוך"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev disqualifies (yoke otherLabor pulled : Bool) : Bool := yoke || (otherLabor && pulled)

theorem textualCase (o p : Bool) :
    ((words.drop 9).take 11 = ["מה", "להלן", "שאר", "עבודות", "פוסלות", "בה", "אף", "כאן", "שאר", "עבודות", "פוסלות"]) ∧
    (disqualifies false true true = true ∧ disqualifies true o p = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases p <;> decide

theorem consequence  :
    ((words.drop 65).take 4 = ["אף", "כאן", "עד", "שתמשוך"]) ∧
    (disqualifies false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OtherLaborsUntilItPulls

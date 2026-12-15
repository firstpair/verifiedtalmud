import VerifiedTalmud.Catalog
/-! 78a:4–6. Start with the exclusion for consecrated animals. The two links run through animal tithe to firstborn. Assume the proposed inference from an atypical offspring to a hybrid succeeds. Treat it as a separate argument. -/
namespace Talmud.FromConsecratedAnimalsToTheFirstborn
open Catalog

def paragraph4 : List String := ["אי", "למעשר", "תחת", "תחת", "יליף", "מקדשים"]
def paragraph5 : List String := ["אי", "לבכור", "העברה", "העברה", "יליף", "ממעשר"]
def paragraph6 : List String := ["אי", "נמי", "נדמה", "אמרת", "לא", "דכתיב", "(במדבר", "יח,", "יז)", "אך", "בכור", "שור", "עד", "שיהא", "הוא", "שור", "ובכורו", "שור", "כלאים", "מבעיא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev byAnalogy (under passing : Bool) := under && passing
abbrev excluded (under passing independent : Bool) := byAnalogy under passing || independent

theorem textualCase (u p : Bool) :
    ((words.drop 0).take 6 = ["אי", "למעשר", "תחת", "תחת", "יליף", "מקדשים"] ∧
     (words.drop 6).take 6 = ["אי", "לבכור", "העברה", "העברה", "יליף", "ממעשר"]) ∧
    (byAnalogy u p = false ↔ u = false ∨ p = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases p <;> decide

theorem consequence (u p : Bool) :
    ((words.drop 12).take 5 = ["אי", "נמי", "נדמה", "אמרת", "לא"] ∧
     (words.drop 24).take 8 = ["עד", "שיהא", "הוא", "שור", "ובכורו", "שור", "כלאים", "מבעיא"]) ∧
    (excluded u p true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases p <;> decide

end Talmud.FromConsecratedAnimalsToTheFirstborn

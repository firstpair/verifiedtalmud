import VerifiedTalmud.Catalog
/-! 118b:12–13. Extract the word before the first credibility verdict in each case. The negation occurs where the brother was already known on departure. Both orders precede each verdict. Count both occurrences of afterward before the first verdict in each report. -/
namespace Talmud.PriorKnowledgeOfABrotherOverseas
open Catalog

def paragraph12 : List String := ["ניתן", "לי", "יבם", "במדינת", "הים", "אמרה", "מת", "בעלי", "ואחר", "כך", "מת", "יבמי", "יבמי", "ואחר", "כך", "בעלי", "נאמנת"]
def paragraph13 : List String := ["הלכה", "היא", "ובעלה", "ויבמה", "למדינת", "הים", "אמרה", "מת", "בעלי", "ואחר", "כך", "יבמי", "יבמי", "ואחר", "כך", "בעלי", "אינה", "נאמנת", "שאין", "האשה", "נאמנת", "לומר", "מת", "יבמי", "שתנשא", "ולא", "מתה", "אחותה", "שתכנס", "לביתו", "ואין", "האיש", "נאמן", "לומר", "מת", "אחי", "שייבם", "אשתו", "ולא", "מתה", "אשתו", "שישא", "אחותה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev reports68 (known : Bool) := if known then paragraph13 else paragraph12
abbrev verdict68 (known : Bool) := let p := reports68 known; (p.take (p.idxOf "נאמנת")).getLast?

theorem textualCase (k : Bool) :
    ((words.drop 0).take 5 = ["ניתן", "לי", "יבם", "במדינת", "הים"] ∧
     (words.drop 12).take 5 = ["יבמי", "ואחר", "כך", "בעלי", "נאמנת"] ∧
     (words.drop 17).take 6 = ["הלכה", "היא", "ובעלה", "ויבמה", "למדינת", "הים"] ∧
     (words.drop 29).take 6 = ["יבמי", "ואחר", "כך", "בעלי", "אינה", "נאמנת"]) ∧
    ((verdict68 k = some "אינה" ↔ k = true) ∧ (verdict68 k = some "בעלי" ↔ k = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    ((words.drop 6).take 10 = ["מת", "בעלי", "ואחר", "כך", "מת", "יבמי", "יבמי", "ואחר", "כך", "בעלי"] ∧
     (words.drop 24).take 9 = ["מת", "בעלי", "ואחר", "כך", "יבמי", "יבמי", "ואחר", "כך", "בעלי"]) ∧
    (((reports68 k).takeWhile (fun w => w != "נאמנת")).count "ואחר" = 2) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PriorKnowledgeOfABrotherOverseas

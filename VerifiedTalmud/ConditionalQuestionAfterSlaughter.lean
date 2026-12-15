import VerifiedTalmud.Catalog
/-! 7a:3–4. Assume coverage through a later stage includes the earlier stage. Compare violations after designation and after slaughter. Model the conditional as implication. Even accepting both implications leaves either common truth value possible. -/
namespace Talmud.ConditionalQuestionAfterSlaughter
open Catalog

def paragraph3 : List String := ["עד", "כאן", "לא", "מיבעיא", "ליה", "אלא", "עשה", "דלאחר", "שחיטה", "אבל", "עשה", "דלאחר", "הפרשה", "לא", "קא", "מיבעיא", "ליה"]
def paragraph4 : List String := ["דלמא", "אם", "תימצי", "לומר", "קאמר:"]

def words : List String := paragraph3 ++ paragraph4
abbrev consistentStages (afterDesignation afterSlaughter : Bool) := !afterSlaughter || afterDesignation
abbrev conditionalAnswer (earlier later : Bool) := !earlier || later

theorem textualCase (e : Bool) :
    ((words.drop 6).take 3 = ["עשה", "דלאחר", "שחיטה"] ∧
     (words.drop 9).take 8 = ["אבל", "עשה", "דלאחר", "הפרשה", "לא", "קא", "מיבעיא", "ליה"]) ∧
    ((consistentStages e false && consistentStages e true) = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e l : Bool) :
    ((words.drop 17).take 5 = ["דלמא", "אם", "תימצי", "לומר", "קאמר:"]) ∧
    ((consistentStages e l && conditionalAnswer e l) = true ↔ e = l) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

end Talmud.ConditionalQuestionAfterSlaughter

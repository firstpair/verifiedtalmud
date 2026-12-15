import VerifiedTalmud.Catalog
/-! 19a:16. The other offerings provide the counterexample to inferring indispensability solely from that word. The statute marker works independently. Adding the law marker changes no verdict under this answer. -/
namespace Talmud.StatuteWithoutTheWordLaw
open Catalog

def words : List String := ["והרי", "שאר", "קרבנות", "דכתיב", "בהו", "תורה", "ולא", "מעכבי", "תורה", "בעיא", "חוקה", "וחוקה", "לא", "בעיא", "תורה"]

abbrev essential (law statute : Bool) := (law && statute) || statute

theorem textualCase  :
    ((words.drop 1).take 7 = ["שאר", "קרבנות", "דכתיב", "בהו", "תורה", "ולא", "מעכבי"]) ∧
    (essential true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    ((words.drop 8).take 7 = ["תורה", "בעיא", "חוקה", "וחוקה", "לא", "בעיא", "תורה"]) ∧
    (essential l true = true ∧ essential l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.StatuteWithoutTheWordLaw

import VerifiedTalmud.Catalog
/-! 62a:1. The flag for mere honor fixes the case excluded in the opening clause. Test the proposed explanation of the baraita only. Treat love and fear as alternative explanations. No conclusion about the final ruling is assumed. -/
namespace Talmud.HonorAndTheProposedAlternative
open Catalog

def words : List String := ["ואי", "לא", "קבליה", "עליה", "באלוה", "לא", "כלום", "הוא", "אלא", "לאו", "מאהבה", "ומיראה"]

abbrev candidate (honorOnly love fear : Bool) := !honorOnly && (love || fear)

theorem textualCase (l f : Bool) :
    ((words.drop 0).take 8 = ["ואי", "לא", "קבליה", "עליה", "באלוה", "לא", "כלום", "הוא"]) ∧
    (candidate true l f = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

theorem consequence (l f : Bool) :
    ((words.drop 8).take 4 = ["אלא", "לאו", "מאהבה", "ומיראה"]) ∧
    (candidate false l f = false ↔ l = false ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases f <;> decide

end Talmud.HonorAndTheProposedAlternative

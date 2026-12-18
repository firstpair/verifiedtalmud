import VerifiedTalmud.Catalog
/-! 85b:14 and 86a:1. The scope of the exception in the objection. -/
namespace Talmud.TheExceptionForComparableProhibitions
open Catalog

def question : List String := ["ועל", "לא", "תעשה", "גמור", "לא", "ורמינהו", "אלו", "הן", "קלות", "עשה", "ולא", "תעשה"]
def reply : List String := ["חוץ", "(שמות", "כ,", "ו)", "מלא", "תשא", "לא", "תשא", "וכל", "דדמי", "ליה"]

inductive Kind1766 where | positive | ordinaryNegative | vainOath | comparable deriving DecidableEq
abbrev minor1766 (broad : Bool) : Kind1766 → Bool
  | .positive | .ordinaryNegative => true
  | .vainOath => false
  | .comparable => !broad
theorem textualCase (k : Kind1766) :
    ((question.drop 6 = ["אלו","הן","קלות","עשה","ולא","תעשה"]) ∧
     (reply.take 1 = ["חוץ"])) ∧
    (minor1766 false k = false ↔ k = .vainOath) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide
theorem consequence (k : Kind1766) :
    (reply.drop 6 = ["לא","תשא","וכל","דדמי","ליה"]) ∧
    (minor1766 false k ≠ minor1766 true k ↔ k = .comparable) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TheExceptionForComparableProhibitions

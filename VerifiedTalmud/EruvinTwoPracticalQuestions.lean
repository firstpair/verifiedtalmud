import VerifiedTalmud.Catalog
/-! 41b:17–19. The answer about accepting hardship with love belongs to the preceding discussion. The second occurrence introduces advance preparation of shrouds. The proof distinguishes the two textual answers, without treating the list as a clinical prediction. -/
namespace Talmud.EruvinTwoPracticalQuestions
open Catalog

def paragraph17 : List String := ["למאי", "נפקא", "מינה", "לקבולי", "מאהבה"]
def paragraph18 : List String := ["שלשה", "מתין", "כשהן", "מספרין", "ואלו", "הן", "חולי", "מעיין", "וחיה", "והדרוקן"]
def paragraph19 : List String := ["למאי", "נפקא", "מינה", "למשמושי", "בהו", "זוודתא:"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
inductive Question where
  | earlier | later
  deriving DecidableEq
inductive Answer where
  | acceptWithLove | prepareShrouds
  deriving DecidableEq
def reply : Question → Answer
  | .earlier => .acceptWithLove
  | .later => .prepareShrouds

theorem textualCase  :
    ((words.drop 0).take 5 = ["למאי", "נפקא", "מינה", "לקבולי", "מאהבה"]) ∧
    (reply .earlier = .acceptWithLove) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (q : Question) :
    ((words.drop 5).take 4 = ["שלשה", "מתין", "כשהן", "מספרין"] ∧
     (words.drop 15).take 6 = ["למאי", "נפקא", "מינה", "למשמושי", "בהו", "זוודתא:"]) ∧
    (reply q = .prepareShrouds ↔ q = .later) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.EruvinTwoPracticalQuestions

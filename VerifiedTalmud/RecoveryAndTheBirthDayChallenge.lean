import VerifiedTalmud.Catalog
/-! 71b:1–2. Fix the final calendar day. Compare the proposed analogy with the exact elapsed time rule. Treat the analogy as a question. The Boolean selects the full interval reading. -/
namespace Talmud.RecoveryAndTheBirthDayChallenge
open Catalog

def paragraph1 : List String := ["מעת", "לעת"]
def paragraph2 : List String := ["והתני", "לודאה", "יום", "הבראתו", "כיום", "הולדו", "מאי", "לאו", "מה", "יום", "הולדו", "לא", "בעינן", "מעת", "לעת", "אף", "יום", "הבראתו", "לא", "בעינן", "מעת", "לעת"]

def words : List String := paragraph1 ++ paragraph2
abbrev ready (exactPeriod hourReached : Bool) := !exactPeriod || hourReached

theorem textualCase (h : Bool) :
    ((words.drop 0).take 2 = ["מעת", "לעת"] ∧
     (words.drop 4).take 4 = ["יום", "הבראתו", "כיום", "הולדו"]) ∧
    (ready false h ≠ ready true h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (e : Bool) :
    ((words.drop 10).take 14 = ["מה", "יום", "הולדו", "לא", "בעינן", "מעת", "לעת", "אף", "יום", "הבראתו", "לא", "בעינן", "מעת", "לעת"]) ∧
    (ready e false ≠ ready e true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RecoveryAndTheBirthDayChallenge

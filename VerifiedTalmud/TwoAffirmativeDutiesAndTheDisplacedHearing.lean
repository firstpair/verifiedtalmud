import VerifiedTalmud.Catalog
/-! 106a:1. Track the relative priority of two pending cases. The account describes a mistaken assumption about the favored party. Reconstruct the reported sequence for this litigant without inferring a general rule about judicial conduct. -/
namespace Talmud.TwoAffirmativeDutiesAndTheDisplacedHearing
open Catalog

def words : List String := ["האי", "עשה", "והאי", "עשה", "עשה", "דכבוד", "תורה", "עדיף", "סלקיה", "לדינא", "דיתמי", "ואחתיה", "לדיניה", "כיון", "דחזא", "בעל", "דיניה", "יקרא", "דקא", "עביד", "ליה", "איסתתם", "טענתיה:"]

inductive Hearing where | orphans | honored deriving DecidableEq
abbrev docket (priority : Bool) := if priority then [Hearing.honored,.orphans] else [.orphans,.honored]
inductive Event where | priority | noticed | silenced deriving DecidableEq
abbrev sequenceOfEvents := [Event.priority,.noticed,.silenced]

theorem textualCase (p : Bool) :
    ((words.drop 0).take 8 = ["האי", "עשה", "והאי", "עשה", "עשה", "דכבוד", "תורה", "עדיף"] ∧
     (words.drop 8).take 5 = ["סלקיה", "לדינא", "דיתמי", "ואחתיה", "לדיניה"]) ∧
    ((docket p).head? = some .honored ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 13).take 10 = ["כיון", "דחזא", "בעל", "דיניה", "יקרא", "דקא", "עביד", "ליה", "איסתתם", "טענתיה:"]) ∧
    (sequenceOfEvents.idxOf .priority < sequenceOfEvents.idxOf .noticed ∧ sequenceOfEvents.idxOf .noticed < sequenceOfEvents.idxOf .silenced) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAffirmativeDutiesAndTheDisplacedHearing

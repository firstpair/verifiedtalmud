import VerifiedTalmud.Catalog
/-! 68a:10. For the Rabbis’ reading of the two wives, the reply requires unlike status but one people. Of three suggestions only the High Priest case survives these two tests. The verse is not addressed specifically to a priest. Requiring a general case excludes the remaining suggestion in this list, without asserting that all imaginable cases have been enumerated. -/
namespace Talmud.ThreeProposalsForTheTwoWives
open Catalog

def words : List String := ["ורבנן", "אדמוקי", "לה", "בחייבי", "לאוין", "נוקמא", "בחייבי", "עשה"]

def context68ap11 : List String := ["הני", "חייבי", "עשה", "במאי", "נינהו", "אי", "שתיהן", "מצריות", "שתיהן", "שנואות", "אי", "אחת", "מצרית", "ואחת", "ישראלית", "שתי", "נשים", "מעם", "אחד", "בעינן", "אי", "בעולה", "לכהן", "גדול", "מי", "כתיב", "תהיין", "לכהן"]
inductive Proposal where
  | twoEgyptians | mixed | highPriest
  deriving DecidableEq
def opposed (p : Proposal) := p != .twoEgyptians
def samePeople (p : Proposal) := p != .mixed
def general (p : Proposal) := p != .highPriest

theorem textualCase (p : Proposal) :
    ((words.drop 0).take 8 = ["ורבנן", "אדמוקי", "לה", "בחייבי", "לאוין", "נוקמא", "בחייבי", "עשה"]) ∧
    (((context68ap11.drop 5).take 5 = ["אי", "שתיהן", "מצריות", "שתיהן", "שנואות"] ∧ (context68ap11.drop 15).take 5 = ["שתי", "נשים", "מעם", "אחד", "בעינן"]) ∧ ((opposed p && samePeople p) = true ↔ p = .highPriest)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Proposal) :
    ((words.drop 5).take 3 = ["נוקמא", "בחייבי", "עשה"]) ∧
    (((context68ap11.drop 5).take 5 = ["אי", "שתיהן", "מצריות", "שתיהן", "שנואות"] ∧ (context68ap11.drop 15).take 5 = ["שתי", "נשים", "מעם", "אחד", "בעינן"] ∧ (context68ap11.drop 24).take 4 = ["מי", "כתיב", "תהיין", "לכהן"]) ∧ ((opposed p && samePeople p && general p) = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThreeProposalsForTheTwoWives

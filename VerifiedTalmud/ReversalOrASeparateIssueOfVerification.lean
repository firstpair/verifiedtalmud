import VerifiedTalmud.Catalog
/-! 170a:15–16. Assume the initial conflict depends on retaining the attribution and identifying the two issues. One answer reverses the attribution, the other distinguishes verification of claims. The alternative reading retains the speakers but distinguishes the issue being disputed. -/
namespace Talmud.ReversalOrASeparateIssueOfVerification
open Catalog

def paragraph15 : List String := ["איפוך"]
def paragraph16 : List String := ["ואיבעית", "אימא", "לעולם", "לא", "תיפוך", "אלא", "הכא", "בלברר", "קמיפלגי"]

def words : List String := paragraph15 ++ paragraph16
abbrev conflict75 (reversed sameIssue : Bool) := !reversed && sameIssue

theorem textualCase  :
    ((words.drop 0).take 1 = ["איפוך"] ∧
     (words.drop 1).take 9 = ["ואיבעית", "אימא", "לעולם", "לא", "תיפוך", "אלא", "הכא", "בלברר", "קמיפלגי"]) ∧
    (conflict75 true true = false ∧ conflict75 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 3).take 7 = ["לעולם", "לא", "תיפוך", "אלא", "הכא", "בלברר", "קמיפלגי"]) ∧
    (conflict75 false s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReversalOrASeparateIssueOfVerification

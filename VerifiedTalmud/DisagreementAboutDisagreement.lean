import VerifiedTalmud.Catalog
/-! 82a:1. Hold fixed which interpreter is describing the earlier dispute. Assign each a determinate reading. The first finds a dispute and the second denies one. Distinguish their reports from the merits of the earlier positions. -/
namespace Talmud.DisagreementAboutDisagreement
open Catalog

def words : List String := ["גברא", "אגברא", "קא", "רמית", "מר", "סבר", "פליגי", "ומר", "סבר", "לא", "פליגי"]

inductive Reader where | first | second deriving DecidableEq
open Reader
abbrev reports (r : Reader) (dispute : Bool) := dispute = decide (r = first)

theorem textualCase (r : Reader) :
    ((words.drop 0).take 4 = ["גברא", "אגברא", "קא", "רמית"]) ∧
    (¬ (reports r true ∧ reports r false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r s : Reader) :
    ((words.drop 4).take 7 = ["מר", "סבר", "פליגי", "ומר", "סבר", "לא", "פליגי"]) ∧
    ((reports r true ∧ reports s false) ↔ r = first ∧ s = second) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.DisagreementAboutDisagreement

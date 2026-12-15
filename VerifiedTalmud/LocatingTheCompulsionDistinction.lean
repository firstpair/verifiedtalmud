import VerifiedTalmud.Catalog
/-! 40b:22. Restrict the comparison to the two contexts discussed for the goring animal. The text finds neither condition written for offering eligibility. Assume the baraita requires a context distinguishing compulsion from voluntary action as explained in the aligned edition. -/
namespace Talmud.LocatingTheCompulsionDistinction
open Catalog

def words : List String := ["הכי", "נמי", "מסתברא", "דאי", "אמרת", "לקרבן", "נוגח", "לא", "עשה", "בו", "אונס", "כרצון", "לאו", "אונס", "דידיה", "כתיב", "ולאו", "רצון", "דידיה", "כתיב", "אלא", "לאו", "לקטלא:"]

inductive Context where | offering | judgment deriving DecidableEq
abbrev textualContrast (c : Context) := c = .judgment

theorem textualCase  :
    ((words.drop 12).take 8 = ["לאו", "אונס", "דידיה", "כתיב", "ולאו", "רצון", "דידיה", "כתיב"]) ∧
    (¬ textualContrast .offering) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Context) (h : textualContrast c) :
    ((words.drop 20).take 3 = ["אלא", "לאו", "לקטלא:"]) ∧
    (c ≠ .offering) := by
  refine ⟨by decide, ?_⟩
  unfold textualContrast at h; rw [h]; decide

end Talmud.LocatingTheCompulsionDistinction

import VerifiedTalmud.Catalog
/-! 134b:12. The past claim is rejected in the question. Only its prospective force is at issue. The split reading accepts present effect despite rejecting backdating. The other reading rejects both. No answer is inferred from the dilemma. -/
namespace Talmud.ProspectiveForceOfARetrospectiveClaim
open Catalog

def words : List String := ["איבעיא", "להו", "אמר", "למפרע", "מהו", "להימוניה", "להבא"]

abbrev credit537 (split : Bool) := (false,split)

theorem textualCase (s : Bool) :
    ((words.drop 2).take 5 = ["אמר", "למפרע", "מהו", "להימוניה", "להבא"]) ∧
    ((credit537 s).1 = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 4).take 3 = ["מהו", "להימוניה", "להבא"]) ∧
    (credit537 true = (false,true) ∧ credit537 false = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProspectiveForceOfARetrospectiveClaim

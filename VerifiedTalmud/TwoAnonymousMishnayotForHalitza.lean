import VerifiedTalmud.Catalog
/-! 101b:10. Each argument counts the unattributed mishnayot that require three judges. Refusal was thought to have one and ḥalitza two. Refusal too has two unattributed mishnayot, so the count no longer separates the cases. -/
namespace Talmud.TwoAnonymousMishnayotForHalitza
open Catalog

def words : List String := ["התם", "חד", "סתמא", "והכא", "תרי", "סתמי", "התם", "נמי", "תרי", "סתמי", "נינהו", "דתנן", "מיאנה", "או", "שחלצה", "בפניו", "ישאנה", "מפני", "שהוא", "בב\"ד"]

abbrev authoritative (anonymous : Nat) : Bool := anonymous ≥ 2
abbrev distinguishes (refusals halitza : Nat) : Bool := authoritative halitza && !authoritative refusals

theorem textualCase  :
    ((words.drop 0).take 6 = ["התם", "חד", "סתמא", "והכא", "תרי", "סתמי"]) ∧
    (distinguishes 1 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["התם", "נמי", "תרי", "סתמי", "נינהו"]) ∧
    (distinguishes 2 2 = false ∧ authoritative 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoAnonymousMishnayotForHalitza

import VerifiedTalmud.Catalog
/-! 11b:1. Reclining is a plausible independent use in the first case. Track whether preservation is the only apparent reason. Model the mistaken extension as relying both on a conspicuous preservation purpose and a shared end. This is the concern motivating the distinction. -/
namespace Talmud.AnAlternativeUseForTheSpreadHide
open Catalog

def words : List String := ["התם", "לא", "מוכחא", "מלתא", "משום", "דחזי", "למזגא", "עליה", "הכא", "אתי", "למימר", "מאי", "טעמא", "שרו", "לי", "רבנן", "כי", "היכי", "דלא", "לסרח", "מה", "לי", "למשטחינהו", "מה", "לי", "לממלחינהו"]

abbrev apparentPreservation (otherUse : Bool) := !otherUse
abbrev proposedExtension (otherUse samePurpose : Bool) := apparentPreservation otherUse && samePurpose

theorem textualCase  :
    ((words.drop 0).take 8 = ["התם", "לא", "מוכחא", "מלתא", "משום", "דחזי", "למזגא", "עליה"]) ∧
    (apparentPreservation true = false ∧ apparentPreservation false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u s : Bool) :
    ((words.drop 16).take 4 = ["כי", "היכי", "דלא", "לסרח"] ∧
     (words.drop 20).take 6 = ["מה", "לי", "למשטחינהו", "מה", "לי", "לממלחינהו"]) ∧
    (proposedExtension u s = true ↔ u = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases s <;> decide

end Talmud.AnAlternativeUseForTheSpreadHide

import VerifiedTalmud.Catalog
/-! 59a:1. The first flag says the Basin stands between the Entrance Hall and the altar, the second that it is drawn slightly to the south. Between them it must be drawn south, so it is not directly before the entrance. The verse places the altar, not the Basin, at the entrance: nothing may stand directly between them, so the Basin between the hall and the altar is allowed only off to the south. -/
namespace Talmud.BasinDrawnToTheSouth
open Catalog

def words : List String := ["מזבח", "העולה", "וגו'", "מזבח", "בפתח", "אהל", "מועד", "ולא", "כיור", "בפתח", "אהל", "מועד", "היכן", "היה", "נותנו", "בין", "האולם", "ולמזבח", "משוך", "קימעא", "כלפי", "הדרום"]

abbrev allowedAt (between southward : Bool) : Bool := !between || southward

theorem textualCase (b s : Bool) :
    ((words.drop 15).take 7 = ["בין", "האולם", "ולמזבח", "משוך", "קימעא", "כלפי", "הדרום"]) ∧
    (allowedAt b s = false ↔ b = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence  :
    ((words.drop 7).take 5 = ["ולא", "כיור", "בפתח", "אהל", "מועד"]) ∧
    (allowedAt true true = true ∧ allowedAt true false = false ∧ allowedAt false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BasinDrawnToTheSouth

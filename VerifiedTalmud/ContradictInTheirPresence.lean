import VerifiedTalmud.Catalog
/-! 20a:1. In their presence. Also. -/
namespace Talmud.ContradictInTheirPresence
open Catalog

def words : List String := ["וכשם", "שאין", "מזימין", "את", "העדים", "אלא", "בפניהם", "כך", "אין", "מכחישין", "את", "העדים", "אלא", "בפניהם"]

abbrev presence4362 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["וכשם", "שאין", "מזימין", "את", "העדים", "אלא", "בפניהם"]) ∧
    (presence4362 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 7 = ["כך", "אין", "מכחישין", "את", "העדים", "אלא", "בפניהם"]) ∧
    (presence4362 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ContradictInTheirPresence

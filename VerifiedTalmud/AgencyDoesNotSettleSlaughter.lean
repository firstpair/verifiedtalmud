import VerifiedTalmud.Catalog
/-! 71a:12. Granting authority answers the agency question but leaves the fitness requirement in the continuation at 71a:13. Under the view that excludes unfit slaughter, authorization alone cannot cure the failure. Other conditions for payment are held fixed. -/
namespace Talmud.AgencyDoesNotSettleSlaughter
open Catalog

def words : List String := ["ואי", "בטובח", "על", "ידי", "אחר", "מ\"ט", "דרבנן", "דפטרי"]

def context71ap13 : List String := ["אמרי", "מאן", "חכמים", "ר\"ש", "דאמר", "שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה"]
def counts (agent authorized fit : Bool) := (!agent || authorized) && fit

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואי", "בטובח", "על", "ידי", "אחר"]) ∧
    ((context71ap13.drop 5).take 6 = ["שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה"] ∧ (counts true true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (fit : Bool) :
    ((words.drop 5).take 3 = ["מ\"ט", "דרבנן", "דפטרי"]) ∧
    ((context71ap13.drop 5).take 6 = ["שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה"] ∧ (counts true true fit = true ↔ fit = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases fit <;> decide

end Talmud.AgencyDoesNotSettleSlaughter

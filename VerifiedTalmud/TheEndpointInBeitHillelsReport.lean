import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 64b:9. Within the case of the cited baraita, record only whether the period of attribution remains open. Compare the two histories expressly paired in the report. -/
namespace Talmud.TheEndpointInBeitHillelsReport
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "ב\"ה", "אומרים", "עד", "שתחיה", "המכה", "בין", "ראתה", "בין", "לא", "ראתה"]

abbrev applies62 (healed _prior : Bool) := !healed


def participant (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 3).take 1 = ["ב\"ה"]) else
  false

theorem textualCase (h p : Bool) :
    (participant «hillel» = true) ∧
    (((words.drop 3).take 5 = ["ב\"ה", "אומרים", "עד", "שתחיה", "המכה"]) ∧
    (applies62 h p = true ↔ h = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

theorem consequence (h : Bool) :
    (participant «hillel» = true) ∧
    (((words.drop 8).take 5 = ["בין", "ראתה", "בין", "לא", "ראתה"]) ∧
    (applies62 h true = applies62 h false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheEndpointInBeitHillelsReport

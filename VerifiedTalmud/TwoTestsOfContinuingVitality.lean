import VerifiedTalmud.Catalog
/-! 93b:1. Failure to heal supports treating the injured organ as severed while the animal lived. The first field records that argument. The permissive side cites absence of decay as evidence of vitality. Both observations can hold together despite the conflicting conclusions. -/
namespace Talmud.TwoTestsOfContinuingVitality
open Catalog

def words : List String := ["מדלא", "קא", "בריין", "הני", "אבר", "מן", "החי", "נינהו", "מאן", "דשרי", "מדלא", "קא", "מסרחן", "הני", "חיותא", "אית", "בהו"]

abbrev signs580 (heals rots : Bool) := (!heals,!rots)

theorem textualCase (h r : Bool) :
    ((words.drop 0).take 8 = ["מדלא", "קא", "בריין", "הני", "אבר", "מן", "החי", "נינהו"]) ∧
    ((signs580 h r).1 = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

theorem consequence (h r : Bool) :
    ((words.drop 10).take 7 = ["מדלא", "קא", "מסרחן", "הני", "חיותא", "אית", "בהו"]) ∧
    (signs580 h r = (true,true) ↔ h = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

end Talmud.TwoTestsOfContinuingVitality

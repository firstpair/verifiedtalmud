import VerifiedTalmud.Catalog
/-! 32b:13. Moving witnesses from place to place may cause them to withdraw on their own. The court has not directly pressed them to do so in this comparison. With withdrawal fixed, the ground for rejecting the analogy is the court’s direct intervention. -/
namespace Talmud.DirectAndIncidentalWitnessDiscouragement
open Catalog

def words : List String := ["מי", "דמי", "התם", "ממילא", "קא", "מידחו", "הכא", "קא", "דחינן", "להו", "בידים"]

abbrev objection222 (discouraged direct : Bool) := discouraged && direct

theorem textualCase (d : Bool) :
    ((words.drop 2).take 4 = ["התם", "ממילא", "קא", "מידחו"]) ∧
    (objection222 d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (x : Bool) :
    ((words.drop 6).take 5 = ["הכא", "קא", "דחינן", "להו", "בידים"]) ∧
    (objection222 true x ≠ objection222 true false ↔ x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.DirectAndIncidentalWitnessDiscouragement

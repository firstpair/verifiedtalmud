import VerifiedTalmud.Catalog
/-! 14a:5–6. Represent the two teachings as ordered reports, not as dates of actual utterance. The second report is offered as evidence of acceptance. -/
namespace Talmud.ThroneReports
open Catalog

inductive Reading where | david | justice | footstool deriving DecidableEq
open Reading
def says (p : Person) (second : Bool) (r : Reading) :=
  (p = «rabbi-akiva» ∧ r = if second then justice else david) ∨
  (p = «rabbi-yose-hagelili» ∧ r = justice) ∨ (p = «rabbi-elazar-b-azaryah» ∧ r = footstool)

theorem convergence (b : Bool) (r : Reading) :
    says «rabbi-akiva» b r ∧ says «rabbi-yose-hagelili» b r ↔ b = true ∧ r = justice := by
  cases b <;> cases r <;> unfold says <;> decide

theorem stillDisagree (b : Bool) (r : Reading) :
    ¬ (says «rabbi-akiva» b r ∧ says «rabbi-elazar-b-azaryah» b r) := by
  cases b <;> cases r <;> unfold says <;> decide

def assigned (p : Person) (b : Bool) (king : Person) := says p b david ∧ king = «king-david»
theorem firstAlone (b : Bool) : assigned «rabbi-akiva» b «king-david» ↔ b = false := by
  cases b <;> unfold assigned says <;> decide

end Talmud.ThroneReports

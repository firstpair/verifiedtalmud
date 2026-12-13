import VerifiedTalmud.Catalog
/-! 78b:6. DISPUTE Compare the sandal-strap example under a prior public stipulation or its absence. -/
namespace Talmud.PurimDiversion
open Catalog

def allowed (p : Person) (stipulated : Prop) := p = «rabban-shimon-b-gamliel-(ii)» ∨ (p = «rabbi-meir» ∧ stipulated)

theorem condition (s : Prop) :
    (allowed «rabban-shimon-b-gamliel-(ii)» s ∧ ¬allowed «rabbi-meir» s) ↔ ¬s := by
  simp [allowed,show «rabbi-meir» ≠ «rabban-shimon-b-gamliel-(ii)» by decide]

theorem common (s : Prop) : (allowed «rabban-shimon-b-gamliel-(ii)» s ∧ allowed «rabbi-meir» s) ↔ s := by
  simp [allowed,show «rabbi-meir» ≠ «rabban-shimon-b-gamliel-(ii)» by decide]

end Talmud.PurimDiversion

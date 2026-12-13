import VerifiedTalmud.Catalog

namespace Talmud.BetrothalEvidence
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 1:6:1.
MODELING: For the particular timing dispute assume supporting proof settles the issue. Track whether the wife’s account is accepted. No conclusion about the underlying facts follows. -/

def accepts (p : Person) (proof : Prop) := p=«rabban-gamliel» ∨ p=Person.eliezer ∨ proof

theorem consensus (e : Prop) : (accepts «rabban-gamliel» e ∧ accepts Person.eliezer e ∧ accepts «rabbi-yehoshua-b-hananyah» e) ↔ e := by
  have x : «rabbi-yehoshua-b-hananyah» ≠ «rabban-gamliel» := by decide
  have y : «rabbi-yehoshua-b-hananyah» ≠ Person.eliezer := by decide
  unfold accepts
  grind

theorem undetermined : ∀ e : Prop, accepts «rabban-gamliel» e ∧ accepts Person.eliezer e ∧ (accepts «rabbi-yehoshua-b-hananyah» e ↔ e) := by
  have x : «rabbi-yehoshua-b-hananyah» ≠ «rabban-gamliel» := by decide
  have y : «rabbi-yehoshua-b-hananyah» ≠ Person.eliezer := by decide
  unfold accepts
  grind

end Talmud.BetrothalEvidence

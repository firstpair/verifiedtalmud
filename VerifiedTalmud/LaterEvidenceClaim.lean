import VerifiedTalmud.Catalog

namespace Talmud.LaterEvidenceClaim
open Catalog
set_option autoImplicit false

def admit (p : Person) (u s a : Prop) := p=«rabban-shimon-b-gamliel-(ii)» ∧ ((a ↔ u ∧ ¬s))

theorem rejection (u s a : Prop) (x : admit «rabban-shimon-b-gamliel-(ii)» u s a) : (¬a ↔ ¬u ∨ s) ∧ (a → ¬s) := by
  unfold admit at *
  grind

theorem contrast (u a b : Prop) (x : admit «rabban-shimon-b-gamliel-(ii)» u False a) (y : admit «rabban-shimon-b-gamliel-(ii)» u True b) : (a≠b ↔ u) := by
  unfold admit at *
  grind

end Talmud.LaterEvidenceClaim

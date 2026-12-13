import VerifiedTalmud.Catalog

namespace Talmud.TemporalPlacement
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:2:13.
MODELING: Encode Rav’s reported placements as sufficient requirements. Keep a composite request distinct from a request concerning only one time. -/

def places (p : Person) (past : Prop) (future : Prop) (service : Prop) (thanks : Prop) := p=rav ∧ (future → service) ∧ (past → thanks)

theorem singleSlotLimit (past : Prop) (future : Prop) (service : Prop) (thanks : Prop) : places rav past future service thanks → ¬(service ∧ thanks) → ¬(past ∧ future) := by
  unfold places at *
  grind

theorem uniquePlacement (past : Prop) (future : Prop) (service : Prop) (thanks : Prop) : places rav past future service thanks → past ∨ future → ¬(service ∧ thanks) → (past ↔ thanks) ∧ (future ↔ service) := by
  unfold places at *
  grind

end Talmud.TemporalPlacement

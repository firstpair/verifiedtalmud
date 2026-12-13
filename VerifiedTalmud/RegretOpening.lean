import VerifiedTalmud.Catalog

namespace Talmud.RegretOpening
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 9:1:6.
MODELING: Model Ila’s reply to the novelty objection. Only unforeseeable novelty is assumed to block use of regret here. -/

def usual (p : Person) (regret : Prop) (common : Prop) := p=«rabbi-ila-jerusalem» ∧ (regret → common)

def bar (common : Prop) (novel : Prop) (blocked : Prop) := blocked ↔ novel ∧ ¬common

theorem foreseeableRegret (regret : Prop) (common : Prop) (novel : Prop) (blocked : Prop) : usual «rabbi-ila-jerusalem» regret common → bar common novel blocked → regret → ¬blocked := by
  unfold usual bar at *
  grind

theorem rejectedOpening (regret : Prop) (common : Prop) (novel : Prop) (blocked : Prop) : bar common novel blocked → blocked → regret → novel ∧ ¬usual «rabbi-ila-jerusalem» regret common := by
  unfold usual bar at *
  grind

end Talmud.RegretOpening

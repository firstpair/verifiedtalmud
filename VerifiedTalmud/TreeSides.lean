import VerifiedTalmud.Catalog

namespace Talmud.TreeSides
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 3:3:3.
MODELING: Use Jeremiah’s reconciliation of the tree cases. Restrict to the valid structures and deposits he compares. Do not identify validity with holiday use. -/

def rule (p : Person) (side : Prop) (valid : Prop) (usable : Prop) := p=«rabbi-yirmeyah» ∧ valid ∧ (usable ↔ side)

theorem blockedUse (side : Prop) (valid : Prop) (usable : Prop) : rule «rabbi-yirmeyah» side valid usable ∧ ¬usable ↔ valid ∧ ¬side ∧ ¬usable := by
  unfold rule at *
  grind

theorem crossCase (side : Prop) (valid : Prop) : rule «rabbi-yirmeyah» side valid True → rule «rabbi-yirmeyah» (¬side) valid False ∧ side := by
  unfold rule at *
  grind

end Talmud.TreeSides

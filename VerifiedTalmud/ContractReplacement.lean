import VerifiedTalmud.Catalog

namespace Talmud.ContractReplacement
open Catalog
set_option autoImplicit false

def replacement (p : Person) (g m r : Prop) := p=«abaye» ∧ ((g ∧ m → r))

theorem challenge (g m : Prop) : ¬replacement «abaye» g m False ↔ g ∧ m := by
  unfold replacement at *
  grind

theorem limit (g m : Prop) : (replacement «abaye» g m True ∧ replacement «abaye» g m False) ↔ ¬g ∨ ¬m := by
  unfold replacement at *
  grind

end Talmud.ContractReplacement

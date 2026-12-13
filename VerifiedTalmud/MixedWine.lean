import VerifiedTalmud.Catalog

namespace Talmud.MixedWine
open Catalog
set_option autoImplicit false

def mix (p : Person) (b m : Prop) := p=«abaye» ∧ (b ∨ m)

theorem revision (b m : Prop) : mix «abaye» b m ∧ ¬m ↔ b ∧ ¬m := by
  unfold mix at *
  grind

theorem block (b m : Prop) : ¬mix «abaye» b m ↔ ¬b ∧ ¬m := by
  unfold mix at *
  grind

end Talmud.MixedWine

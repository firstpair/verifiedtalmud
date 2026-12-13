import VerifiedTalmud.Catalog

namespace Talmud.FestivalRepresentative
open Catalog
set_option autoImplicit false

def discharge (p : Person) (r i : Prop) := p=«rabbi-meir» ∧ (r ∨ i)

theorem difference (r i : Prop) : (discharge «rabbi-meir» r i ∧ ¬i) ↔ r ∧ ¬i := by
  unfold discharge at *
  grind

theorem personal (i : Prop) : (discharge «rabbi-meir» True i ↔ discharge «rabbi-meir» False i) ↔ i := by
  unfold discharge at *
  grind

end Talmud.FestivalRepresentative

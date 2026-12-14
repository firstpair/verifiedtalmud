import VerifiedTalmud.Catalog

namespace Talmud.RiverHousesPotential
open Catalog
set_option autoImplicit false

def revision (p : Person) (w v u : Prop) := p=«abaye» ∧ ((v ↔ w) ∧ (u → v))

theorem blocked (w v u : Prop) (h : revision «abaye» w v u) (k : ¬w) : ¬v ∧ ¬u := by
  unfold revision at *
  grind

theorem distinction (u : Prop) : revision «abaye» True True u ∧ ¬revision «abaye» False False True := by
  unfold revision at *
  grind

end Talmud.RiverHousesPotential

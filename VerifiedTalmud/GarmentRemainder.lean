import VerifiedTalmud.Catalog

namespace Talmud.GarmentRemainder
open Catalog
set_option autoImplicit false

def retains (p : Person) (w c : Prop) := p=«abaye» ∧ ¬w ∧ c

theorem switch (c : Prop) : retains «abaye» False c ∧ ¬retains «abaye» True c ↔ c := by
  unfold retains at *
  grind

theorem marriage (w c : Prop) (a : c ∨ ¬w) (x : ¬retains «abaye» w c) : (w ↔ c) := by
  unfold retains at *
  grind

end Talmud.GarmentRemainder

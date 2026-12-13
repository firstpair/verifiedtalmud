import VerifiedTalmud.Catalog

namespace Talmud.VesselSparks
open Catalog
set_option autoImplicit false

def argument (p : Person) (s m : Prop) := p=«rav-huna-b-r-yehoshua» ∧ (s → ¬m)

theorem clear (s m : Prop) (x : argument «rav-huna-b-r-yehoshua» s m) : (m → ¬s) ∧ (s → ¬m) := by
  unfold argument at *
  grind

theorem scope (s m : Prop) (x : argument «rav-huna-b-r-yehoshua» s m) (h : s) (w : Prop) : (¬m ∧ ¬w ↔ ¬w) := by
  unfold argument at *
  grind

end Talmud.VesselSparks

import VerifiedTalmud.Catalog

namespace Talmud.LateWitnessScope
open Catalog
set_option autoImplicit false

def transfer (p : Person) (d c : Prop) := p=«rabbi-oshaya» ∧ (d → c)

theorem one_way (d c : Prop) (x : transfer «rabbi-oshaya» d c) : (¬(d ↔ c) ↔ c ∧ ¬d) ∧ (¬c → ¬d) := by
  unfold transfer at *
  grind

theorem insufficient (c : Prop) : (transfer «rabbi-oshaya» True c ∧ transfer «rabbi-oshaya» False c) ↔ c := by
  unfold transfer at *
  grind

end Talmud.LateWitnessScope

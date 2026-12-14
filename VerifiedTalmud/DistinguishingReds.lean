import VerifiedTalmud.Catalog

namespace Talmud.DistinguishingReds
open Catalog
set_option autoImplicit false

def standard (p : Person) (c d j : Prop) := p=«rav-ashi» ∧ ((j ∧ c → d) ∧ ¬d)

theorem decline (c d j : Prop) (x : standard «rav-ashi» c d j) (k : c) : ¬j ∧ ¬d := by
  unfold standard at *
  grind

theorem limit (c j : Prop) : standard «rav-ashi» c False j ↔ ¬c ∨ ¬j := by
  unfold standard at *
  grind

end Talmud.DistinguishingReds

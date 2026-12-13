import VerifiedTalmud.Catalog

namespace Talmud.IntendedCredit
open Catalog
set_option autoImplicit false

def credited (p : Person) (i o d : Prop) := p=«rav-ashi» ∧ (d ∨ (i ∧ o ∧ ¬d))

theorem shortfall (i o d : Prop) : (credited «rav-ashi» i o d ∧ ¬d) ↔ i ∧ o ∧ ¬d := by
  unfold credited at *
  grind

theorem difference (i d : Prop) : (credited «rav-ashi» i True d ∧ ¬credited «rav-ashi» i False d) ↔ i ∧ ¬d := by
  unfold credited at *
  grind

end Talmud.IntendedCredit

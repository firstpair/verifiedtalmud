import VerifiedTalmud.Catalog

namespace Talmud.TrunkObjection
open Catalog
set_option autoImplicit false

def prediction (p : Person) (u g : Prop) := p=«rav-pappa» ∧ g ∨ p=«rav-zevid» ∧ ¬u

theorem contrast (u g : Prop) : prediction «rav-pappa» u g ∧ ¬prediction «rav-zevid» u g ↔ u ∧ g := by
  have distinct : «rav-pappa» ≠ «rav-zevid» := by decide
  unfold prediction at *
  grind

theorem repair (g : Prop) : (prediction «rav-pappa» False g ↔ prediction «rav-zevid» False g) ↔ g := by
  have distinct : «rav-pappa» ≠ «rav-zevid» := by decide
  unfold prediction at *
  grind

end Talmud.TrunkObjection

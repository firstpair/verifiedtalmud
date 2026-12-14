import VerifiedTalmud.Catalog

namespace Talmud.SpeciesDefaultReading
open Catalog
set_option autoImplicit false

def forewarned (p : Person) (x i : Prop) := ¬i ∧ (p=«rav-zevid» ∨ (p=«rav-pappa» ∧ x))

theorem included (x i : Prop) (h : forewarned «rav-pappa» x i) : forewarned «rav-zevid» x i ∧ ¬i := by
  have distinct : «rav-zevid» ≠ «rav-pappa» := by decide
  unfold forewarned at *
  grind

theorem gap (x i : Prop) : (forewarned «rav-zevid» x i ∧ ¬forewarned «rav-pappa» x i) ↔ ¬x ∧ ¬i := by
  have distinct : «rav-zevid» ≠ «rav-pappa» := by decide
  unfold forewarned at *
  grind

end Talmud.SpeciesDefaultReading

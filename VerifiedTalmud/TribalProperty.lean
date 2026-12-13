import VerifiedTalmud.Catalog

namespace Talmud.TribalProperty
open Catalog
set_option autoImplicit false

def intervention (p : Person) (i c : Prop) := p=«rav-pappa» ∧ (¬i ∨ c)

theorem mix (i c : Prop) : (¬intervention «rav-pappa» i c ∧ intervention «rav-pappa» i True) ↔ i ∧ ¬c := by
  unfold intervention at *
  grind

theorem pool (i j c : Prop) : intervention «rav-pappa» (i ∨ j) c ↔ intervention «rav-pappa» i c ∧ intervention «rav-pappa» j c := by
  unfold intervention at *
  grind

end Talmud.TribalProperty

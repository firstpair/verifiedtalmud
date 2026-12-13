import VerifiedTalmud.Catalog

namespace Talmud.SolarLimits
open Catalog
set_option autoImplicit false

def exclusions (p : Person) (a b c d : Prop) := p=«rav-mesharshiya» ∧ (¬(a ∧ b) ∧ ¬(c ∧ d))

theorem paired (a b c d : Prop) (x : exclusions «rav-mesharshiya» a b c d) (y : a ∧ d) : ¬b ∧ ¬c ∧ exclusions «rav-mesharshiya» a False False d := by
  unfold exclusions at *
  grind

theorem single (a c : Prop) : exclusions «rav-mesharshiya» a False c False ∧ (exclusions «rav-mesharshiya» a True c True ↔ ¬a ∧ ¬c) := by
  unfold exclusions at *
  grind

end Talmud.SolarLimits

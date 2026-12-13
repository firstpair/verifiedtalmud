import VerifiedTalmud.Catalog

namespace Talmud.SprinkleInterval
open Catalog
set_option autoImplicit false

def launder (p : Person) (t f : Nat) := p=«rav-amram» ∧ (t<f)

theorem interval (t a b : Nat) : (launder «rav-amram» t b ∧ ¬ launder «rav-amram» t a) ↔ a≤t ∧ t<b := by
  unfold launder at *
  grind

theorem existsGap (a b : Nat) : (launder «rav-amram» a b ∧ ¬ launder «rav-amram» a a) ↔ a<b := by
  unfold launder at *
  grind

end Talmud.SprinkleInterval

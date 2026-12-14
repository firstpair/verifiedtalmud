import VerifiedTalmud.Catalog

namespace Talmud.DiscardedCloakTest
open Catalog
set_option autoImplicit false

def challenge (p : Person) (d f b : Prop) := p=«rav-pappa» ∧ (d ∧ f ∧ (f → ¬b))

theorem counter (d f b : Prop) (x : challenge «rav-pappa» d f b) : ¬(d → b) ∧ ¬b := by
  unfold challenge at *
  grind

theorem required (d f b : Prop) (x : challenge «rav-pappa» d f b) (c : Prop) (k : d ∧ c → b) : ¬c ∧ ¬(f → c) := by
  unfold challenge at *
  grind

end Talmud.DiscardedCloakTest

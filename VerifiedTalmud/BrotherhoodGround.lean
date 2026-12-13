import VerifiedTalmud.Catalog

namespace Talmud.BrotherhoodGround
open Catalog
set_option autoImplicit false

def criterion (p : Person) (k c : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (k ∨ ¬k ∧ c)

theorem alternative (k c : Prop) : criterion «rabbi-yehudah-b-ilai» k c ∧ ¬k ↔ c ∧ ¬k := by
  unfold criterion at *
  grind

theorem common (k c : Prop) : (criterion «rabbi-yehudah-b-ilai» k c ↔ k) ↔ (c → k) := by
  unfold criterion at *
  grind

end Talmud.BrotherhoodGround

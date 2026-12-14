import VerifiedTalmud.Catalog

namespace Talmud.BeamTopRequirement
open Catalog
set_option autoImplicit false

def passes (p : Person) (h w : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (h<10 ∨ w≥4)

theorem height (h w d : Nat) : (passes «rabbi-yehudah-b-ilai» h w ∧ ¬passes «rabbi-yehudah-b-ilai» (h+d) w) ↔ h<10 ∧ 10≤h+d ∧ w<4 := by
  unfold passes at *
  grind

theorem repair (h w d : Nat) (x : ¬passes «rabbi-yehudah-b-ilai» h w) : passes «rabbi-yehudah-b-ilai» h (w+d) ↔ 4-w≤d := by
  unfold passes at *
  grind

end Talmud.BeamTopRequirement

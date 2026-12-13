import VerifiedTalmud.Catalog

namespace Talmud.DugRecess
open Catalog
set_option autoImplicit false

def room (p : Person) (h d w : Nat) := p=«abaye» ∧ (h < 10 ∧ h+d ≥ 10 ∧ w ≥ 4)

theorem depth (h d w : Nat) (x : room «abaye» h d w) : d>0 ∧ room «abaye» h (10-h) w := by
  unfold room at *
  grind

theorem edge (h d w : Nat) (x : room «abaye» h d w) : (¬room «abaye» h (d-1) w ∧ ¬room «abaye» h d (w-1)) ↔ h+d=10 ∧ w=4 := by
  unfold room at *
  grind

end Talmud.DugRecess

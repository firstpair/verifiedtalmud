import VerifiedTalmud.Catalog

namespace Talmud.EarlyDoorstep
open Catalog
set_option autoImplicit false

def early (p : Person) (g t : Nat) (d : Prop) := p=«rav» ∧ (g<t ∧ d)

theorem respect (g t : Nat) (d : Prop) (x : g<t) : (¬early «rav» g t d ↔ ¬d) := by
  unfold early at *
  grind

theorem delay (g t k : Nat) (d : Prop) (h : early «rav» g t d) : (¬early «rav» (g+k) t d ↔ t-g≤k) := by
  unfold early at *
  grind

end Talmud.EarlyDoorstep

import VerifiedTalmud.Catalog

namespace Talmud.SpoiledThird
open Catalog
set_option autoImplicit false

def early (p : Person) (s t : Nat) := p=«rav» ∧ (0<t ∧ 3*s<t)

theorem boundary (s t : Nat) : (early «rav» s t ∧ ¬early «rav» (s+1) t) ↔ 3*s<t ∧ t≤3*s+3 := by
  unfold early at *
  grind

theorem scaled (s t : Nat) : (early «rav» (s+s) (t+t) ↔ early «rav» s t) ∧ ¬early «rav» s (s+s+s) := by
  unfold early at *
  grind

end Talmud.SpoiledThird

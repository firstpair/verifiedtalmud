import VerifiedTalmud.Catalog

namespace Talmud.StopperLevel
open Catalog
set_option autoImplicit false

def above (p : Person) (h s : Nat) := p=«rav-pappa» ∧ s≤h

theorem change (h s k : Nat) (x : above «rav-pappa» h s) : ¬above «rav-pappa» h (s+k) ↔ h-s<k := by
  unfold above at *
  grind

theorem portion (h s l : Nat) : above «rav-pappa» h s ∧ ¬above «rav-pappa» l s ↔ l<s ∧ s≤h := by
  unfold above at *
  grind

end Talmud.StopperLevel

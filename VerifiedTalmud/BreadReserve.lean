import VerifiedTalmud.Catalog

namespace Talmud.BreadReserve
open Catalog
set_option autoImplicit false

def enough (p : Person) (b n g : Nat) := p=«rav-chisda» ∧ (n+g≤b)

theorem margin (b n g : Nat) (x : enough «rav-chisda» b n g) : g≤b-n ∧ (g=b-n ↔ n+g=b) := by
  unfold enough at *
  grind

theorem tight (b n : Nat) (h : b=n) (g : Nat) : enough «rav-chisda» b n g ↔ g=0 := by
  unfold enough at *
  grind

end Talmud.BreadReserve

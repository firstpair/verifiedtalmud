import VerifiedTalmud.Catalog

namespace Talmud.LowestDinar
open Catalog
set_option autoImplicit false

def claim (p : Person) (s g : Nat) := if p=«abaye» then min (2*s) (2*g) else 0

theorem silver (s g : Nat) : claim «abaye» s g=2*s ↔ s≤g := by
  simp [claim]
  omega

theorem stable (s g d : Nat) (h : s≤g) : claim «abaye» s (g+d)=claim «abaye» s g := by
  simp [claim]
  omega

end Talmud.LowestDinar

import VerifiedTalmud.Catalog

namespace Talmud.OmittedContrast
open Catalog
set_option autoImplicit false

def rank (p : Person) (k t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ k>t

theorem gap (g : Nat) : rank «rabbi-yochanan-b-napacha» 6 (4+g) ↔ g<2 := by
  unfold rank at *
  grind

theorem discount (d : Nat) : rank «rabbi-yochanan-b-napacha» (6-d) 4 ↔ d≤1 := by
  unfold rank at *
  grind

end Talmud.OmittedContrast

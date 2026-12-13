import VerifiedTalmud.Catalog

namespace Talmud.SeventhEve
open Catalog
set_option autoImplicit false

def candidate (p : Person) (s t : Nat) := p=«rabbi-akiva» ∧ (s+6≤t ∧ t<s+7)

theorem start (s t : Nat) (x : candidate «rabbi-akiva» s t) (y : t=14) : s=8 := by
  unfold candidate at *
  grind

theorem exclude (s t : Nat) (x : s+7≤t) : ¬candidate «rabbi-akiva» s t ∧ ¬candidate «rabbi-akiva» s (t+1) := by
  unfold candidate at *
  grind

end Talmud.SeventhEve

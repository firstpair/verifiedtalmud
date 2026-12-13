import VerifiedTalmud.Catalog

namespace Talmud.RitesCount
open Catalog
set_option autoImplicit false

def accounts (p : Person) (n j a : Nat) := p=«abaye» ∧ (0<n ∧ j=1 ∧ a=n)

theorem split (n j a : Nat) (x : accounts «abaye» n j a) : j<a ↔ 1<n := by
  unfold accounts at *
  grind

theorem three (j a : Nat) (x : accounts «abaye» 3 j a) : a-j=2 ∧ j+j+j=a := by
  unfold accounts at *
  grind

end Talmud.RitesCount

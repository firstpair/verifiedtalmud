import VerifiedTalmud.Catalog

namespace Talmud.SatiatedMeal
open Catalog
set_option autoImplicit false

def first (p : Person) (h f s : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ (h+f≥s)

theorem shortfall (h f s : Nat) (x : h<s) : first «rebbi-yose-b-rebbu-abun» h f s ↔ s-h≤f := by
  unfold first at *
  grind

theorem necessity (h f s : Nat) : (first «rebbi-yose-b-rebbu-abun» h f s ∧ ¬ first «rebbi-yose-b-rebbu-abun» h 0 s) ↔ h<s ∧ s≤h+f := by
  unfold first at *
  grind

end Talmud.SatiatedMeal

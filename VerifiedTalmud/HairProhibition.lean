import VerifiedTalmud.Catalog

namespace Talmud.HairProhibition
open Catalog
set_option autoImplicit false

def collection (s f : Nat) := (s+f=5 ∧ s=4)

theorem balance (s f : Nat) (x : collection s f) : f=1 ∧ s=4*f ∧ f<s := by
  unfold collection at *
  grind

theorem split (s f k : Nat) (x : collection s f) (a : k≤5) : (5-k≥f ↔ k≤s) ∧ (5-k=f ↔ k=s) := by
  unfold collection at *
  grind

end Talmud.HairProhibition

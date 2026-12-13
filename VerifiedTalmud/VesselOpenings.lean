import VerifiedTalmud.Catalog

namespace Talmud.VesselOpenings
open Catalog
set_option autoImplicit false

def remains (p : Person) (stage cutoff : Nat) :=
  p = «rava» ∧ stage < cutoff

theorem classify (n : Nat) :
    (¬remains «rava» n 3 ∧ remains «rava» n 5) ↔ n=3 ∨ n=4 := by
  unfold remains at *
  grind

theorem locate (n k : Nat) :
    (¬remains «rava» n k ∧ remains «rava» n (k+1)) ↔ n=k := by
  unfold remains at *
  grind

end Talmud.VesselOpenings

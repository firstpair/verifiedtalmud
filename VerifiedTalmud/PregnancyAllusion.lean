import VerifiedTalmud.Catalog

namespace Talmud.PregnancyAllusion
open Catalog
set_option autoImplicit false

def threshold (p : Person) (n t : Nat) := p=«rabbi-meir» ∧ (t=9 ∧ (n=7 ∨ n=9))

theorem distinguish (n t : Nat) (x : threshold «rabbi-meir» n t) : n=t ↔ n=9 := by
  unfold threshold at *
  grind

theorem seven (n t : Nat) (x : threshold «rabbi-meir» n t) (y : n≠t) : t-n=2 ∧ n=7 := by
  unfold threshold at *
  grind

end Talmud.PregnancyAllusion

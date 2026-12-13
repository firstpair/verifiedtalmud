import VerifiedTalmud.Catalog

namespace Talmud.WithheldCycles
open Catalog
set_option autoImplicit false

def qualifies (p : Person) (periods : Nat) :=
  p = «rabbi-meir» ∧ 2 ≤ periods

theorem interval (n k : Nat) :
    qualifies «rabbi-meir» (n+k) ∧ n+k<3 ↔ n≤2 ∧ k=2-n := by
  simp [qualifies]
  omega

theorem next (n : Nat) :
    qualifies «rabbi-meir» n ↔ 3 ≤ n+1 := by
  simp [qualifies]

end Talmud.WithheldCycles

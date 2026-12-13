import VerifiedTalmud.Catalog

namespace Talmud.DelilahWitnesses
open Catalog
set_option autoImplicit false

def sequence (p : Person) (s h d : Nat) := p=«delilah» ∧ (h<s ∧ s<d)

theorem dislocation (s h d : Nat) (x : sequence «delilah» s h d) : ¬ sequence «delilah» h s d ∧ 2≤d-h := by
  unfold sequence at *
  grind

theorem intermediate (s : Nat) (x : sequence «delilah» s 18 20) : s=19 ∧ ¬ sequence «delilah» s 18 19 := by
  unfold sequence at *
  grind

end Talmud.DelilahWitnesses

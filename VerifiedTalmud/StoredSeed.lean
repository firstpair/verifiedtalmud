import VerifiedTalmud.Catalog

namespace Talmud.StoredSeed
open Catalog
set_option autoImplicit false

def counted (p : Person) (n q : Nat) (s : Prop) := p=«rabbi-meir» ∧ (q≤n ∨ s ∧ 0<n)

theorem extra (n q : Nat) : (counted «rabbi-meir» n q True ∧ ¬counted «rabbi-meir» n q False) ↔ 0<n ∧ n<q := by
  unfold counted at *
  grind

theorem noRaise (n q : Nat) (s : Prop) (h : q≤n) : counted «rabbi-meir» n q s ∧ counted «rabbi-meir» n q False := by
  unfold counted at *
  grind

end Talmud.StoredSeed

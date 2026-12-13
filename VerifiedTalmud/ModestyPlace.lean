import VerifiedTalmud.Catalog

namespace Talmud.ModestyPlace
open Catalog
set_option autoImplicit false

def locations (p : Person) (d n : Nat) (m : Prop) := p=«rava» ∧ (d≠n ∧ m)

theorem reject (d n : Nat) (m : Prop) (h : locations «rava» d n m) : ¬(m → d=n) ∧ ¬(d≠n → ¬m) := by
  unfold locations at *
  grind

theorem independence (d n : Nat) (h : d≠n) : locations «rava» d n True ∧ ¬locations «rava» d n False := by
  unfold locations at *
  grind

end Talmud.ModestyPlace

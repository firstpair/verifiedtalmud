import VerifiedTalmud.Catalog

namespace Talmud.AdarTables
open Catalog
set_option autoImplicit false

def tables (p : Person) (d r : Nat) := p=«rabbi-yoshiah» ∧ (d≤15 ∧ r=15-d)

theorem advance (d r : Nat) (x : tables «rabbi-yoshiah» d r) (q : 0<d) : (14≤r ↔ d=1) ∧ r≤14 := by
  unfold tables at *
  grind

theorem temple (d r : Nat) (x : tables «rabbi-yoshiah» d r) : 25-d=r+10 ∧ (14≤25-d ↔ d≤11) := by
  unfold tables at *
  grind

end Talmud.AdarTables

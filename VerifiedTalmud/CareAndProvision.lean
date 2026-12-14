import VerifiedTalmud.Catalog

namespace Talmud.CareAndProvision
open Catalog
set_option autoImplicit false

def maxim (p : Person) (n c r : Prop) := p=«shmuel-(amora)» ∧ ((n → ¬c) ∧ (¬c → r))

theorem result (n c r : Prop) (x : maxim «shmuel-(amora)» n c r) (k : n) : r ∧ ¬c := by
  unfold maxim at *
  grind

theorem converse (n c r : Prop) (x : maxim «shmuel-(amora)» n c r) (h : ¬r) : c ∧ ¬n ∧ maxim «shmuel-(amora)» False True True := by
  unfold maxim at *
  grind

end Talmud.CareAndProvision

import VerifiedTalmud.Catalog

namespace Talmud.SingleShelter
open Catalog
set_option autoImplicit false

def capacity (p : Person) (a b : Nat) := p=«rabbi-yirmeyah» ∧ (a+b≤1)

theorem possible : capacity «rabbi-yirmeyah» 1 0 ∧ capacity «rabbi-yirmeyah» 0 1 ∧ ¬capacity «rabbi-yirmeyah» 1 1 := by
  unfold capacity at *
  grind

theorem joint (a b : Nat) (x : capacity «rabbi-yirmeyah» a b) : (0<a → b=0) ∧ (0<b → a=0) ∧ a≤1 := by
  unfold capacity at *
  grind

end Talmud.SingleShelter

import VerifiedTalmud.Catalog

namespace Talmud.TempleAscent
open Catalog
set_option autoImplicit false

def ranking (p : Person) (t i c : Nat) := (p=«king-david» ∨ p=«samuel-(prophet)») ∧ c<i ∧ i<t

theorem strict (t i c : Nat) (x : ranking «king-david» t i c) : c+2≤t := by
  have distinct : «king-david» ≠ «samuel-(prophet)» := by decide
  unfold ranking at *
  grind

theorem common (t i j c : Nat) (x : ranking «king-david» t i c) (y : ranking «samuel-(prophet)» t j c) (a : t=c+2) : i=j ∧ j=c+1 := by
  have distinct : «king-david» ≠ «samuel-(prophet)» := by decide
  unfold ranking at *
  grind

end Talmud.TempleAscent

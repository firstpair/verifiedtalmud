import VerifiedTalmud.Catalog

namespace Talmud.MonthlyRejoicing
open Catalog

/- SOURCE: Taanit 29a:18.
MODELING: Assume a common comparison level and ordered integer levels. Rav supplies directions, not equal changes. -/

def directions (p : Person) (av : Nat) (normal : Nat) (adar : Nat) := p=rav ∧ av<normal ∧ normal<adar

theorem separation (av : Nat) (normal : Nat) (adar : Nat) : directions rav av normal adar → av+2≤adar := by
  unfold directions at *
  grind

theorem balancedException (av : Nat) (normal : Nat) (adar : Nat) : directions rav av normal adar → (normal-av=adar-normal ↔ av+adar=2*normal) := by
  unfold directions at *
  grind

end Talmud.MonthlyRejoicing

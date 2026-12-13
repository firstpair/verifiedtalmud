import VerifiedTalmud.Catalog

namespace Talmud.AttributeGroups
open Catalog

/- SOURCE: Chagigah 12a:13.
MODELING: Rav lists ten attributes. Group the first three cognitive terms and next three terms together, then count the justice and mercy pairs separately. -/

def inventory (p : Person) (knowledge : Nat) (power : Nat) (justice : Nat) (mercy : Nat) := p=rav ∧ knowledge=3 ∧ power=3 ∧ justice+mercy+knowledge+power=10

theorem residualCount (knowledge : Nat) (power : Nat) (justice : Nat) (mercy : Nat) : inventory rav knowledge power justice mercy → justice+mercy=4 := by
  unfold inventory at *
  grind

theorem groupingCheck (knowledge : Nat) (power : Nat) (justice : Nat) (mercy : Nat) : inventory rav knowledge power justice mercy → (justice=mercy ↔ justice=2 ∧ mercy=2) := by
  unfold inventory at *
  grind

end Talmud.AttributeGroups

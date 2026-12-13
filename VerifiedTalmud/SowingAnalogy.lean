import VerifiedTalmud.Catalog

namespace Talmud.SowingAnalogy
open Catalog

/- SOURCE: Pesachim 87b:14.
MODELING: Elazar’s analogy compares sowing with growth of the community. Test a strict net gain when the original group is retained, without converting agricultural units to people. -/

def growth (p : Person) (seed : Nat) (yieldCount : Nat) (addition : Nat) := p=«rabbi-elazar-b-pedat» ∧ yieldCount=seed+addition ∧ seed<yieldCount

theorem newMembers (seed : Nat) (yieldCount : Nat) (addition : Nat) : growth «rabbi-elazar-b-pedat» seed yieldCount addition → addition>0 := by
  unfold growth at *
  grind

theorem lostPremise (seed : Nat) (yieldCount : Nat) : ¬growth «rabbi-elazar-b-pedat» seed yieldCount 0 := by
  unfold growth at *
  grind

end Talmud.SowingAnalogy

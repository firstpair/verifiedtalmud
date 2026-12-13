import VerifiedTalmud.Catalog

namespace Talmud.ReservedLoaf
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 3:3:4.
MODELING: Eliezer’s proposed handling of a batch after baking all loaves. Measure the final allocation with exactly one left. -/

def result (p : Person) (baked : Nat) (taken : Nat) := p=Person.eliezer ∧ taken+1=baked

theorem nonemptyRemainder (baked : Nat) (taken : Nat) : result Person.eliezer baked taken → 0<baked ∧ taken<baked := by
  unfold result at *
  grind

theorem minimalResidual (baked : Nat) (taken : Nat) (other : Nat) : result Person.eliezer baked taken → other<baked → other≤taken := by
  unfold result at *
  grind

end Talmud.ReservedLoaf

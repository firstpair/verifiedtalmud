import VerifiedTalmud.Catalog

namespace Talmud.DelayedBenefits
open Catalog

/- SOURCE: Meilah 18b:8–11.
MODELING: Anonymous baraita. Aggregate qualifying consumption and benefit in common discrete units against one peruta even at different times. Do not infer that periods beyond the examples impose a cutoff. -/

def joins (one other unit : Nat) := unit≤one+other

theorem gap (x y u : Nat) (h : x<u) : joins x y u ↔ u-x≤y := by
  unfold joins at *
  grind

theorem move (x y u k : Nat) (h : k≤x) : joins (x-k) (y+k) u ↔ joins x y u := by
  unfold joins at *
  grind

theorem edge (x y u : Nat) : ¬joins x y u ∧ joins x (y+1) u ↔ x+y+1=u := by
  unfold joins at *
  grind

end Talmud.DelayedBenefits

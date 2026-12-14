import VerifiedTalmud.Catalog

namespace Talmud.FivefoldCorrespondence
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:7:3.
MODELING: Pair the five paternal benefits and five duties numerically only. Assume disjoint matched pairs. No specific mapping asserted. -/

def ledger (benefits : Nat) (duties : Nat) (paired : Nat) := benefits=5 ∧ duties=5 ∧ paired≤benefits

theorem equalRemainder (benefits : Nat) (duties : Nat) (paired : Nat) : ledger benefits duties paired → benefits-paired=duties-paired := by
  unfold ledger at *
  grind

theorem completionTest (benefits : Nat) (duties : Nat) (paired : Nat) : ledger benefits duties paired → benefits-paired+(duties-paired)<2 → paired=5 := by
  unfold ledger at *
  grind

end Talmud.FivefoldCorrespondence

import VerifiedTalmud.Catalog

namespace Talmud.OrdinaryBowingCount
open Catalog

/- SOURCE: Berakhot 34a:14–15.
MODELING: For Bar Kappara's ordinary worshipper count beginning and end of each of two distinct designated blessings once. Compare bowing at every blessing. -/

def practice (p : Person) (blessings : Nat) (selected : Nat) (bows : Nat) := p=«bar-kappara» ∧ selected=2 ∧ selected≤blessings ∧ bows=2*selected

theorem excessAtAllEndpoints (blessings : Nat) (selected : Nat) (bows : Nat) : practice «bar-kappara» blessings selected bows → 2*blessings-bows=2*(blessings-2) := by
  unfold practice at *
  grind

theorem whenCountsConcealPractice (blessings : Nat) (selected : Nat) (bows : Nat) : practice «bar-kappara» blessings selected bows → (bows=2*blessings ↔ blessings=2) := by
  unfold practice at *
  grind

end Talmud.OrdinaryBowingCount

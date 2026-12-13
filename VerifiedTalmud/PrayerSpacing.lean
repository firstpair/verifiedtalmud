import VerifiedTalmud.Catalog

namespace Talmud.PrayerSpacing
open Catalog

/- SOURCE: Berakhot 31a:23.
MODELING: Compare clustering with the distribution inferred from David, using ordinal times within a day beginning at evening. Require distinct successive slots. -/

def spaced (p : Person) (evening : Nat) (morning : Nat) (noon : Nat) := p=«king-david» ∧ evening<morning ∧ morning<noon

theorem minimumSeparation (evening : Nat) (morning : Nat) (noon : Nat) : spaced «king-david» evening morning noon → evening+2≤noon := by
  unfold spaced at *
  grind

theorem tightSchedule (evening : Nat) (morning : Nat) (noon : Nat) : spaced «king-david» evening morning noon → noon=evening+2 → morning=evening+1 := by
  unfold spaced at *
  grind

end Talmud.PrayerSpacing

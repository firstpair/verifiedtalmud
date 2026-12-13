import VerifiedTalmud.Catalog

namespace Talmud.BlessingVesselMaximality
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:4:14.
MODELING: Represent Shimon ben Halafta's comparison on two arbitrary alternative vessels using comparable capacities. No uniqueness of a maximal vessel is assumed. -/

def maximal (p : Person) (peace : Nat) (first : Nat) (second : Nat) := p=«shimon-b-chalafta» ∧ first≤peace ∧ second≤peace

theorem combinedBound (peace : Nat) (first : Nat) (second : Nat) : maximal «shimon-b-chalafta» peace first second → first+second≤2*peace := by
  unfold maximal at *
  grind

theorem equalityTest (peace : Nat) (first : Nat) (second : Nat) : maximal «shimon-b-chalafta» peace first second → (first+second=2*peace ↔ first=peace ∧ second=peace) := by
  unfold maximal at *
  grind

end Talmud.BlessingVesselMaximality

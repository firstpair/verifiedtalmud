import VerifiedTalmud.Catalog

namespace Talmud.DewCounting
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 11:2:8.
MODELING: Shimon’s reply counts water and dew twice although one kind. Assume the other entries correspond individually to distinct kinds. Eight is the challenger’s proposed count only. -/

def listRule (p : Person) (other : Nat) (entries : Nat) (kinds : Nat) := p=«shimon-bar-yochai» ∧ entries=other+2 ∧ kinds=other+1

theorem countingSurplus (other : Nat) (entries : Nat) (kinds : Nat) : listRule «shimon-bar-yochai» other entries kinds → entries=kinds+1 := by
  unfold listRule at *
  grind

theorem proposedEighth (other : Nat) (entries : Nat) (kinds : Nat) : listRule «shimon-bar-yochai» other entries kinds → (entries=8 ↔ kinds=7) := by
  unfold listRule at *
  grind

end Talmud.DewCounting

import VerifiedTalmud.Catalog

namespace Talmud.NightStart
open Catalog

/- SOURCE: Megillah 19a:11–12.
MODELING: Shimon’s reading begins at On that night. Compare suffix coverage with the full reading on a common ordered scale starting at zero. -/

def covers (p : Person) (start : Nat) (night : Nat) := p=«shimon-bar-yochai» ∧ start≤night

def whole (start : Nat) := start=0

theorem coverageRelation (start : Nat) (night : Nat) : whole start → covers «shimon-bar-yochai» start night := by
  unfold covers whole at *
  grind

theorem strictExtension (night : Nat) : (∃ n, covers «shimon-bar-yochai» n night ∧ n≠0) ↔ 0<night := by
  unfold covers
  constructor
  · rintro ⟨n,h,k⟩; grind
  · intro h; exact ⟨night,by grind⟩

end Talmud.NightStart

import VerifiedTalmud.Catalog

namespace Talmud.TreeAtTheWall
open Catalog

/- SOURCE: Makkot 12a:19–21.
MODELING: Compare attribution to canopy with pointwise second tithe status at the wall. Set true for inside. -/

def branch (canopy : Prop) (result : Prop) := result ↔ canopy

def wall (point : Prop) (result : Prop) := result ↔ point

theorem contradictionExplained (canopy : Prop) (point : Prop) (result : Prop) : ¬(branch canopy result ↔ wall point result) ↔ ¬(canopy ↔ point) := by
  unfold branch wall at *
  grind

theorem twoPoints (canopy : Prop) (point : Prop) (result : Prop) : wall point result → ∀ b : Prop, wall (¬point) b → ¬(result ↔ b) ∧ ¬(branch canopy result ∧ branch canopy b) := by
  unfold branch wall at *
  grind

end Talmud.TreeAtTheWall

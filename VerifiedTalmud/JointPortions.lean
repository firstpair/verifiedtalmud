import VerifiedTalmud.Catalog

namespace Talmud.JointPortions
open Catalog

/- SOURCE: Chullin 135b:7–9.
MODELING: Two owners. Distinguish ordinary partnership from the mixed ownership exception for grain. Use Rava as the reporting authority. The two catalog entries for Ilai are left unresolved. -/

inductive Kind where | fleece | grain | dough
open Kind
def ordinary (p : Person) (k : Kind) :=
  p = rava ∧ (k = grain ∨ k = dough)
def grainDue (p : Person) (joint mixed : Prop) :=
  p = rava ∧ ¬ (joint ∧ mixed)

theorem analogyFails :
    ordinary rava dough ∧ ¬ ordinary rava fleece ∧
    ¬ ∃ flag : Prop, (flag ↔ ordinary rava dough) ∧ (flag ↔ ordinary rava fleece) := by
  simp [ordinary]

theorem exceptional (joint mixed : Prop) :
    (grainDue rava joint mixed ∧ joint) ↔ joint ∧ ¬ mixed := by
  simp [grainDue]
  <;> grind

theorem inference (joint mixed : Prop) :
    (grainDue rava joint mixed ↔ ¬ joint) ↔ (joint → mixed) := by
  simp [grainDue]
  <;> grind

end Talmud.JointPortions

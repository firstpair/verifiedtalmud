import VerifiedTalmud.Catalog

namespace Talmud.SeedDomainContrast
open Catalog

/- SOURCE: Jerusalem Talmud Peah 1:4:3.
MODELING: Compare ordinary usage with the inclusive sowing expression in the reply. Tree denotes the contested tree seeds, and ordinary the items conventionally called seed. -/

def usage (ordinary : Prop) (counted : Prop) := counted ↔ ordinary

def inclusive (tree : Prop) (ordinary : Prop) (counted : Prop) := counted ↔ ordinary ∨ tree

theorem exactScopeChange (tree : Prop) (ordinary : Prop) (counted : Prop) : inclusive tree ordinary counted → (¬usage ordinary counted ↔ tree ∧ ¬ordinary) := by
  unfold usage inclusive at *
  grind

theorem twoIndependentExclusions (tree : Prop) (ordinary : Prop) (counted : Prop) : inclusive tree ordinary counted → ¬counted → ¬ordinary ∧ ¬tree ∧ usage ordinary counted ∧ ¬inclusive True ordinary counted := by
  unfold usage inclusive at *
  grind

end Talmud.SeedDomainContrast

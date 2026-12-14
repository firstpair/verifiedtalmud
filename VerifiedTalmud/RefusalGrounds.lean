import VerifiedTalmud.Catalog

namespace Talmud.RefusalGrounds
open Catalog

/- SOURCE: Gittin 57b:15–17.
MODELING: Translate the stated monotheistic replies as a constraint on legitimate worship of another deity. Test it separately from the direct prohibition on bowing. -/

def principle (unique : Prop) (other : Prop) (worship : Prop) := unique → other → ¬worship

def ban (other : Prop) (worship : Prop) := other → ¬worship

theorem convergence (unique : Prop) (other : Prop) (worship : Prop) : unique → (principle unique other worship ↔ ban other worship) := by
  unfold principle ban at *
  grind

theorem independence (unique : Prop) (other : Prop) (worship : Prop) : principle unique other worship ∧ ¬ban other worship ↔ ¬unique ∧ other ∧ worship := by
  unfold principle ban at *
  grind

end Talmud.RefusalGrounds

import VerifiedTalmud.Catalog

namespace Talmud.VerseEnding
open Catalog

/- SOURCE: Rosh Hashanah 32a:23.
MODELING: Fix a proper beginning. Contrast prescribed prophetic completion with Yosei’s retrospective acceptance of a Torah ending, retaining the restriction on adverse themes. -/

def ideal (propheticEnd : Prop) (adverse : Prop) := propheticEnd ∧ ¬adverse

def accepted (p : Person) (torahEnd : Prop) (propheticEnd : Prop) (adverse : Prop) := p=«rabbi-yose-b-chalafta» ∧ (propheticEnd ∨ torahEnd) ∧ ¬adverse

theorem additionalCase (torahEnd : Prop) (propheticEnd : Prop) (adverse : Prop) : accepted «rabbi-yose-b-chalafta» torahEnd propheticEnd adverse ∧ ¬ideal propheticEnd adverse ↔ torahEnd ∧ ¬propheticEnd ∧ ¬adverse := by
  unfold ideal accepted at *
  grind

theorem independentDefect (torahEnd : Prop) (propheticEnd : Prop) (adverse : Prop) : torahEnd ∨ propheticEnd → (¬accepted «rabbi-yose-b-chalafta» torahEnd propheticEnd adverse ↔ adverse) := by
  unfold accepted at *
  grind

end Talmud.VerseEnding

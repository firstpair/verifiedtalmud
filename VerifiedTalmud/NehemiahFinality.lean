import VerifiedTalmud.Catalog

namespace Talmud.NehemiahFinality
open Catalog

/- SOURCE: Yevamot 50b:4–5.
MODELING: Nehemiah treats both concluding acts as final regardless of position. Compare the first view’s dependence on whether intercourse came first. Restrict attention to these two acts. -/

def nehemiahFinality (p : Person) (release : Prop) (firstAct : Prop) := p=«rabbi-nehemiyah» ∧ (¬(release ∨ firstAct))

theorem criterion (release : Prop) : nehemiahFinality «rabbi-nehemiyah» release False ∧ ¬nehemiahFinality «rabbi-nehemiyah» release True ↔ ¬release := by
  unfold nehemiahFinality at *
  grind

theorem consequence (firstAct : Prop) : nehemiahFinality «rabbi-nehemiyah» False firstAct ∧ ¬nehemiahFinality «rabbi-nehemiyah» True firstAct ↔ ¬firstAct := by
  unfold nehemiahFinality at *
  grind

end Talmud.NehemiahFinality

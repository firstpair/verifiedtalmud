import VerifiedTalmud.Catalog

namespace Talmud.CompetenceInDocuments
open Catalog

/- SOURCE: Kiddushin 13a:12.
MODELING: Interpret Shmuel's warning as a joint knowledge prerequisite for engagement in these matters, not as a professional qualification test in all domains. -/

def criterion (p : Person) (divorce : Prop) (betrothal : Prop) (engages : Prop) (compliant : Prop) := p=«shmuel-(amora)» ∧ (compliant ↔ (engages → divorce ∧ betrothal))

theorem oneSpecialtyInsufficient (divorce : Prop) (betrothal : Prop) (engages : Prop) (compliant : Prop) : criterion «shmuel-(amora)» divorce betrothal engages compliant → ¬(divorce ↔ betrothal) → (compliant ↔ ¬engages) := by
  unfold criterion at *
  grind

theorem locatingTheGap (divorce : Prop) (betrothal : Prop) (engages : Prop) (compliant : Prop) : criterion «shmuel-(amora)» divorce betrothal engages compliant → divorce → (¬compliant ↔ engages ∧ ¬betrothal) := by
  unfold criterion at *
  grind

end Talmud.CompetenceInDocuments

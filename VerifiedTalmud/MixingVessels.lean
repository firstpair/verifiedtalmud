import VerifiedTalmud.Catalog

namespace Talmud.MixingVessels
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:4:3.
MODELING: Distinguish the two schools in a cup and the narrower bath rule. Use Johanan ben Nuri for the bath restriction in the stated alignment. -/

def first (coldAdded : Prop) (valid : Prop) := valid ↔ ¬coldAdded

def second (cup : Prop) (coldAdded : Prop) (valid : Prop) := valid ↔ cup ∨ ¬coldAdded

def bath (p : Person) (cup : Prop) (coldAdded : Prop) (valid : Prop) := p=«rabbi-yohanan-b-nuri» ∧ (¬cup → (valid ↔ ¬coldAdded))

theorem exactContrast (cup : Prop) (coldAdded : Prop) (valid : Prop) : ¬(first coldAdded valid ↔ second cup coldAdded valid) ↔ cup ∧ coldAdded := by
  unfold first second at *
  grind

theorem bathAgreement (cup : Prop) (coldAdded : Prop) (valid : Prop) : ¬cup → second cup coldAdded valid → first coldAdded valid ∧ bath «rabbi-yohanan-b-nuri» cup coldAdded valid := by
  unfold first second bath at *
  grind

end Talmud.MixingVessels

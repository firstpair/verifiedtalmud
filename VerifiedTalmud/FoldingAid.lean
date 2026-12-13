import VerifiedTalmud.Catalog

namespace Talmud.FoldingAid
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 15:3:2.
MODELING: Haggai reports the two-person restriction and the bench is assimilated to that assistance. Fix a primary folder and omit other conditions. -/

def blocked (p : Person) (secondPerson : Prop) (bench : Prop) := p=«rabbi-haggai» ∧ (secondPerson ∨ bench)

theorem additionalFolding (secondPerson : Prop) (bench : Prop) : blocked «rabbi-haggai» secondPerson bench ∧ ¬secondPerson ↔ bench ∧ ¬secondPerson := by
  unfold blocked at *
  grind

theorem replacingAssistance (secondPerson : Prop) (bench : Prop) : blocked «rabbi-haggai» secondPerson bench ↔ blocked «rabbi-haggai» bench secondPerson := by
  unfold blocked at *
  grind

end Talmud.FoldingAid

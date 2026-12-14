import VerifiedTalmud.Catalog

namespace Talmud.SinaiPresence
open Catalog

/- SOURCE: Shabbat 146a:1.
MODELING: Restrict to Ashi’s explanation for converts in the narrative, treating representative presence as an additional route. -/

def reply (p : Person) (physical : Prop) (representation : Prop) (included : Prop) := p=«rav-ashi» ∧ (included ↔ physical ∨ representation)

def strict (physical : Prop) (included : Prop) := included ↔ physical

theorem difference (physical : Prop) (representation : Prop) (included : Prop) : reply «rav-ashi» physical representation included → (¬strict physical included ↔ ¬physical ∧ representation) := by
  unfold reply strict at *
  grind

theorem requiredGround (physical : Prop) (representation : Prop) (included : Prop) : reply «rav-ashi» physical representation included → ¬physical → (included ↔ representation) := by
  unfold reply at *
  grind

end Talmud.SinaiPresence

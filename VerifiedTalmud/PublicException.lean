import VerifiedTalmud.Catalog

namespace Talmud.PublicException
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:2:1.
MODELING: Compare only the barber case. Meir bars it anywhere, while the sages discriminate by location. -/

def meir (p : Person) (allowed : Prop) := p=«rabbi-meir» ∧ ¬allowed

def others (publicPlace : Prop) (allowed : Prop) := allowed ↔ publicPlace

theorem determinateAgreement (publicPlace : Prop) (allowed : Prop) : meir «rabbi-meir» allowed ∧ others publicPlace allowed ↔ ¬publicPlace ∧ ¬allowed := by
  unfold meir others at *
  grind

theorem publicDivergence (publicPlace : Prop) (allowed : Prop) : publicPlace → (meir «rabbi-meir» allowed ↔ ¬others publicPlace allowed) := by
  unfold meir others at *
  grind

end Talmud.PublicException

import VerifiedTalmud.Catalog

namespace Talmud.ShilohConstruction
open Catalog

/- SOURCE: Zevachim 118a:13–14.
MODELING: Yohanan reconciles house and tent descriptions at Shiloh. Represent their support as lower stonework and upper curtains without a solid roof. -/

def shilohConstruction (p : Person) (stone : Prop) (curtains : Prop) (roof : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((stone ∧ ¬roof) ∧ (curtains ∧ ¬roof))

theorem criterion (stone : Prop) (curtains : Prop) : shilohConstruction «rabbi-yochanan-b-napacha» stone curtains False ↔ stone ∧ curtains := by
  unfold shilohConstruction at *
  grind

theorem consequence (stone : Prop) (curtains : Prop) : shilohConstruction «rabbi-yochanan-b-napacha» stone curtains False ∧ ¬shilohConstruction «rabbi-yochanan-b-napacha» stone curtains True ↔ stone ∧ curtains := by
  unfold shilohConstruction at *
  grind

end Talmud.ShilohConstruction

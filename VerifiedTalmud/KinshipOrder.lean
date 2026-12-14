import VerifiedTalmud.Catalog

namespace Talmud.KinshipOrder
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:8:4.
MODELING: Flags mean the prohibition applies to the given composite relationship. Compare co-wife of a relative with relative of a co-wife. Stronger denotes the target of Ila's reported inference without choosing between the Hebrew wording about a brother and the English reference to sisters. -/

def asymmetry (relativeFirst : Prop) (coFirst : Prop) := relativeFirst ∧ ¬coFirst

def transfer (p : Person) (relativeFirst : Prop) (stronger : Prop) := p=«rabbi-ila-jerusalem» ∧ (relativeFirst → stronger)

theorem orderSensitivity (relativeFirst : Prop) (coFirst : Prop) : asymmetry relativeFirst coFirst → ¬(relativeFirst ↔ coFirst) := by
  unfold asymmetry at *
  grind

theorem extensionIsDirectional (relativeFirst : Prop) (coFirst : Prop) (stronger : Prop) : asymmetry relativeFirst coFirst → transfer «rabbi-ila-jerusalem» relativeFirst stronger → stronger ∧ ¬coFirst := by
  unfold asymmetry transfer at *
  grind

end Talmud.KinshipOrder

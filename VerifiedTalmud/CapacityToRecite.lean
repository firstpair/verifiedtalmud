import VerifiedTalmud.Catalog

namespace Talmud.CapacityToRecite
open Catalog

/- SOURCE: Yevamot 104b:6–8.
MODELING: Apply Zeira's distinction to the recitation problem in Rava's explanation. Track the recitation requirement alone. -/

def capacity (p : Person) (capable : Prop) (recited : Prop) := p=«rav-zera» ∧ (recited ∨ capable)

def strictRule (recited : Prop) := recited

theorem possibleOmission (capable : Prop) (recited : Prop) : capacity «rav-zera» capable recited ∧ ¬strictRule recited ↔ capable ∧ ¬recited := by
  unfold capacity strictRule at *
  grind

theorem physicalConstraint (capable : Prop) (recited : Prop) : (recited → capable) → (¬capacity «rav-zera» capable recited ↔ ¬capable) := by
  unfold capacity at *
  grind

end Talmud.CapacityToRecite

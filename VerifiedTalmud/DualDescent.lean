import VerifiedTalmud.Catalog

namespace Talmud.DualDescent
open Catalog

/- SOURCE: Yevamot 97b:10–11.
MODELING: Sheshet treats the maternal link as salient even with paternal kinship. Compare with reporting paternal descent preferentially for converts or freed brothers in the discussed case. -/

def dualDescent (p : Person) (father : Prop) (mother : Prop) := p=«rav-sheshet» ∧ (mother ∧ ¬(mother ∧ ¬father))

theorem criterion (father : Prop) (mother : Prop) : dualDescent «rav-sheshet» father mother ↔ father ∧ mother := by
  unfold dualDescent at *
  grind

theorem consequence (father : Prop) (mother : Prop) : ¬dualDescent «rav-sheshet» father mother ↔ ¬father ∨ ¬mother := by
  unfold dualDescent at *
  grind

end Talmud.DualDescent

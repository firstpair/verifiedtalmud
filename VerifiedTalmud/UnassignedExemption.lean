import VerifiedTalmud.Catalog

namespace Talmud.UnassignedExemption
open Catalog

/- SOURCE: Yevamot 20b:18.
MODELING: Yohanan and Elazar disagree about the co-wife’s exemption. The report does not allocate the two verdicts. Use only the named pair’s disagreement, without resolving either view. -/

def unassignedExemption (p : Person) (yohanan : Prop) (elazar : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (yohanan ↔ ¬elazar)

theorem criterion (elazar : Prop) : unassignedExemption «rabbi-yochanan-b-napacha» True elazar ↔ ¬elazar := by
  unfold unassignedExemption at *
  grind

theorem consequence : unassignedExemption «rabbi-yochanan-b-napacha» True False ∧ unassignedExemption «rabbi-yochanan-b-napacha» False True := by
  unfold unassignedExemption at *
  grind

end Talmud.UnassignedExemption

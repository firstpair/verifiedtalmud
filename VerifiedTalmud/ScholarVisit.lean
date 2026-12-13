import VerifiedTalmud.Catalog

namespace Talmud.ScholarVisit
open Catalog

/- SOURCE: Chagigah 5b:17–18.
MODELING: Rabbi’s counterfactual concerns receiving this personal blessing by joining the visit. The companion’s visit is held separate. -/

def reason (p : Person) (joins : Prop) (blessed : Prop) := p=rabi ∧ (¬joins → ¬blessed)

theorem receiptImpliesVisit (joins : Prop) (blessed : Prop) (companion : Prop) : reason rabi joins blessed → companion → blessed → joins := by
  unfold reason at *
  grind

theorem noProxy (joins : Prop) (blessed : Prop) (companion : Prop) : reason rabi joins blessed → companion → ¬joins → ¬blessed ∧ ¬(companion → blessed) := by
  unfold reason at *
  grind

end Talmud.ScholarVisit

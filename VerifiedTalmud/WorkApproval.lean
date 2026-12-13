import VerifiedTalmud.Catalog

namespace Talmud.WorkApproval
open Catalog

/- SOURCE: Pesachim 26b:2–3.
MODELING: Pappa combines written and read forms by requiring satisfaction even with incidental work. Assume personally initiated work is satisfactory. -/

def workApproval (p : Person) (personal : Prop) (incidental : Prop) (satisfied : Prop) := p=«rav-pappa» ∧ (personal ∨ (incidental ∧ satisfied))

theorem criterion (personal : Prop) (incidental : Prop) (satisfied : Prop) : workApproval «rav-pappa» personal incidental satisfied ∧ ¬personal ↔ incidental ∧ satisfied ∧ ¬personal := by
  unfold workApproval at *
  grind

theorem consequence (personal : Prop) (incidental : Prop) (satisfied : Prop) : (personal ∨ incidental) ∧ ¬workApproval «rav-pappa» personal incidental satisfied ↔ incidental ∧ ¬satisfied ∧ ¬personal := by
  unfold workApproval at *
  grind

end Talmud.WorkApproval

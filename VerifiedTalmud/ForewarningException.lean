import VerifiedTalmud.Catalog

namespace Talmud.ForewarningException
open Catalog

/- SOURCE: Bava Kamma 31a:2–3.
MODELING: Model the suggestion that Huna's ordinary restraint survives the incident because prior warning supplies an exception. Do not infer a duty to announce from warning. -/

def qualified (p : Person) (warned : Prop) (announce : Prop) := p=«rav-huna» ∧ (¬warned → ¬announce)

def absolute (announce : Prop) := ¬announce

theorem explainingTheIncident (warned : Prop) (announce : Prop) : qualified «rav-huna» warned announce ∧ ¬absolute announce ↔ warned ∧ announce := by
  unfold qualified absolute at *
  grind

theorem roomForDiscretion (warned : Prop) : (qualified «rav-huna» warned True ∧ qualified «rav-huna» warned False) ↔ warned := by
  unfold qualified at *
  grind

end Talmud.ForewarningException

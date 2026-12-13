import VerifiedTalmud.Catalog

namespace Talmud.JehuBalsam
open Catalog

/- SOURCE: Horayot 11b:13–14.
MODELING: Apply the Davidic restriction to Jehu and distinguish ceremony from its substance. Assume exactly the two oils considered and no misuse. -/

def caseOfJehu (p : Person) (dispute : Prop) (ceremony : Prop) (sacred : Prop) (balsam : Prop) := p=«yehu» ∧ (ceremony → dispute) ∧ (ceremony ↔ sacred ∨ balsam)

def restriction (p : Person) (sacred : Prop) := p=rava ∧ ¬sacred

theorem whatTheIncidentRequires (dispute : Prop) (ceremony : Prop) (sacred : Prop) (balsam : Prop) : caseOfJehu «yehu» dispute ceremony sacred balsam → restriction rava sacred → ceremony → dispute ∧ balsam := by
  unfold caseOfJehu restriction at *
  grind

theorem noExceptionalSacredUse (dispute : Prop) (ceremony : Prop) (sacred : Prop) (balsam : Prop) : caseOfJehu «yehu» dispute ceremony sacred balsam → ¬balsam → (restriction rava sacred ↔ ¬ceremony) := by
  unfold caseOfJehu restriction at *
  grind

end Talmud.JehuBalsam

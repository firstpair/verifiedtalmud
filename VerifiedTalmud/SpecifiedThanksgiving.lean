import VerifiedTalmud.Catalog

namespace Talmud.SpecifiedThanksgiving
open Catalog

/- SOURCE: Beitzah 19b:14–15.
MODELING: Test whether explicit specification could bypass the requirement of uncommitted resources. Assume the reported thanks-offering already carries its own obligation. -/

def caseRule (alreadyBound : Prop) (joy : Prop) (festival : Prop) := alreadyBound ∧ joy ∧ (festival → ¬alreadyBound)

def extension (specified : Prop) (festival : Prop) := specified → festival

theorem specificationFails (specified : Prop) (alreadyBound : Prop) (joy : Prop) (festival : Prop) : caseRule alreadyBound joy festival → (extension specified festival ↔ ¬specified) := by
  unfold caseRule extension at *
  grind

theorem separateEnds (specified : Prop) (alreadyBound : Prop) (joy : Prop) (festival : Prop) : caseRule alreadyBound joy festival → specified → joy ∧ ¬festival ∧ ¬extension specified festival := by
  unfold caseRule extension at *
  grind

end Talmud.SpecifiedThanksgiving

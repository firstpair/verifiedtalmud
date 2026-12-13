import VerifiedTalmud.Catalog

namespace Talmud.ConductivityObjection
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 7:1:3.
MODELING: Retain separate local and whole-object predicates in the answer to Yehuda. Compare the suggested analogy as requiring the same whole-object result under local heating. The propositions are textual premises. -/

def response (woodPart : Prop) (woodAll : Prop) (metalPart : Prop) (metalAll : Prop) := (woodPart → ¬woodAll) ∧ (metalPart → metalAll)

def parallelCase (p : Person) (woodPart : Prop) (woodAll : Prop) (metalPart : Prop) (metalAll : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (woodPart ∧ metalPart → (woodAll ↔ metalAll))

theorem simultaneousTest (woodPart : Prop) (woodAll : Prop) (metalPart : Prop) (metalAll : Prop) : response woodPart woodAll metalPart metalAll → (¬parallelCase «rabbi-yehudah-b-ilai» woodPart woodAll metalPart metalAll ↔ woodPart ∧ metalPart) := by
  unfold response parallelCase at *
  grind

theorem diagnosingACommonObservation (woodPart : Prop) (woodAll : Prop) (metalPart : Prop) (metalAll : Prop) : response woodPart woodAll metalPart metalAll → (woodAll ∧ metalAll → ¬woodPart) ∧ (¬woodAll ∧ ¬metalAll → ¬metalPart) := by
  unfold response at *
  grind

end Talmud.ConductivityObjection

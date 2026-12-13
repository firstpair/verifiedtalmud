import VerifiedTalmud.Catalog

namespace Talmud.SabbaticalInquiryRisk
open Catalog

/- SOURCE: Jerusalem Talmud Demai 3:1:9.
MODELING: Represent Phineas's explanation of the lenient teaching as a risk argument. Inquiry may divert the household and thereby create the graver untithed-dough risk. Conditional premises are not empirical predictions. -/

def danger (p : Person) (inquiry : Prop) (diverted : Prop) (unseparated : Prop) := p=«rabbi-pinchas» ∧ (inquiry → diverted) ∧ (diverted → unseparated)

theorem incompatibleSafeguards (inquiry : Prop) (diverted : Prop) (unseparated : Prop) : danger «rabbi-pinchas» inquiry diverted unseparated → ¬unseparated → ¬inquiry ∧ ¬diverted := by
  unfold danger at *
  grind

theorem whereTheChainBreaks (inquiry : Prop) (diverted : Prop) (unseparated : Prop) : inquiry → ¬unseparated → ¬danger «rabbi-pinchas» inquiry diverted unseparated ∧ ((inquiry → diverted) ↔ ¬(diverted → unseparated)) := by
  unfold danger at *
  grind

end Talmud.SabbaticalInquiryRisk

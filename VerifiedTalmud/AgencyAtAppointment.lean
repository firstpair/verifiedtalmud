import VerifiedTalmud.Catalog

namespace Talmud.AgencyAtAppointment
open Catalog

/- SOURCE: Nazir 12b:1–2.
MODELING: Compare later availability in the proposed betrothal analogy with the objection requiring personal ability at appointment. Model authorization as an implication rather than a duty. -/

def proposal (later : Prop) (authorized : Prop) := later → authorized

def objection (now : Prop) (authorized : Prop) := authorized → now

theorem delayedPossibility (now : Prop) (later : Prop) (authorized : Prop) : later → ¬now → ¬(proposal later authorized ∧ objection now authorized) := by
  unfold proposal objection at *
  grind

theorem whatRemainsOpen (now : Prop) (later : Prop) : (proposal later True ∧ objection now True ∧ proposal later False ∧ objection now False) ↔ now ∧ ¬later := by
  unfold proposal objection at *
  grind

end Talmud.AgencyAtAppointment

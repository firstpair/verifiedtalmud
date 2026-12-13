import VerifiedTalmud.Catalog

namespace Talmud.ExitRenewal
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 3:5:4.
MODELING: Compare Rabbi Tarfon's initial incremental test with Rabbi Akiva's reentry ruling for this already impure individual. Distinguish added desecration from a renewed act. -/

def increment (p : Person) (exited : Prop) (returned : Prop) (added : Prop) := p=«rabbi-tarfon» ∧ exited ∧ returned ∧ added

def renewal (p : Person) (exited : Prop) (returned : Prop) := p=Person.akiva ∧ exited ∧ returned

theorem renewalWithoutIncrease (exited : Prop) (returned : Prop) (added : Prop) : ¬(increment «rabbi-tarfon» exited returned added ↔ renewal Person.akiva exited returned) ↔ exited ∧ returned ∧ ¬added := by
  unfold increment renewal at *
  grind

theorem observationOfLiability (exited : Prop) (returned : Prop) (added : Prop) : increment «rabbi-tarfon» exited returned added ∨ renewal Person.akiva exited returned → ((increment «rabbi-tarfon» exited returned added ↔ renewal Person.akiva exited returned) ↔ added) := by
  unfold increment renewal at *
  grind

end Talmud.ExitRenewal

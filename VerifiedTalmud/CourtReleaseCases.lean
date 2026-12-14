import VerifiedTalmud.Catalog

namespace Talmud.CourtReleaseCases
open Catalog

/- SOURCE: Makkot 23a:17.
MODELING: Compare Samuel's departure exception with the separate interruption cases. Keep the prior procedural condition fixed. These are legal statuses only. -/

def departure (p : Person) (departed : Prop) (exempt : Prop) := p=«shmuel-(amora)» ∧ (departed → exempt)

def interrupted (departed : Prop) (later : Prop) (exempt : Prop) := ¬departed → (exempt ↔ later)

theorem twoIndependentRoutes (departed : Prop) (later : Prop) (exempt : Prop) : departure «shmuel-(amora)» departed exempt → interrupted departed later exempt → (exempt ↔ departed ∨ later) := by
  unfold departure interrupted at *
  grind

theorem limitOfTheObjection (departed : Prop) (later : Prop) (exempt : Prop) : departure «shmuel-(amora)» departed exempt → interrupted departed later exempt → ¬later → (exempt ↔ departed) := by
  unfold departure interrupted at *
  grind

end Talmud.CourtReleaseCases

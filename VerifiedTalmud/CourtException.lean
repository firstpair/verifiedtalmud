import VerifiedTalmud.Catalog

namespace Talmud.CourtException
open Catalog
set_option autoImplicit false

def precedents (p : Person) (h g a c : Prop) := p=«rabban-gamliel» ∧ (c ∧ ((h ∧ g) ∨ (a ∧ ¬g)))

theorem onlyHouse (h g a c : Prop) (u : ¬(h ∧ a)) : (precedents «rabban-gamliel» h g a c ∧ h) ↔ h ∧ g ∧ c := by
  unfold precedents at *
  grind

theorem sharedRationale (g c : Prop) : (precedents «rabban-gamliel» True g False c ∨ precedents «rabban-gamliel» False g True c) ↔ c := by
  unfold precedents at *
  grind

end Talmud.CourtException

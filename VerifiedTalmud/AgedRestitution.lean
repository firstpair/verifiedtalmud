import VerifiedTalmud.Catalog

namespace Talmud.AgedRestitution
open Catalog
set_option autoImplicit false

def response (p : Person) (c l : Prop) := p=«rabbi-meir» ∧ (¬c ∨ l)

theorem distinction (c : Prop) : response «rabbi-meir» c True ∧ ¬response «rabbi-meir» c False ↔ c := by
  unfold response at *
  grind

theorem underdetermined (l : Prop) : response «rabbi-meir» True l ∧ response «rabbi-meir» False l ↔ l := by
  unfold response at *
  grind

end Talmud.AgedRestitution

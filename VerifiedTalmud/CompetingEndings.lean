import VerifiedTalmud.Catalog

namespace Talmud.CompetingEndings
open Catalog
set_option autoImplicit false

def account (p : Person) (c e q : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((c ∨ e) ∧ ¬(c ∧ e) ∧ q)

theorem common (c e q : Prop) (x : account «rabbi-yochanan-b-napacha» c e q) : q ∧ (c ↔ ¬e) := by
  unfold account at *
  grind

theorem underdetermined (q : Prop) : (account «rabbi-yochanan-b-napacha» True False q ∧ account «rabbi-yochanan-b-napacha» False True q) ↔ q := by
  unfold account at *
  grind

end Talmud.CompetingEndings

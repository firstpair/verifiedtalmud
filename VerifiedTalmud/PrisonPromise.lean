import VerifiedTalmud.Catalog

namespace Talmud.PrisonPromise
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 8:6:1–2.
MODELING: Fix the custody case in which a promise counts. Model only eligibility to join a group. -/

def eligible (p : Person) (inside promise group : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (inside ∨ promise) ∧ group

theorem gap (a g : Prop) : eligible «rabbi-yochanan-b-napacha» True a g ∧ ¬eligible «rabbi-yochanan-b-napacha» False a g ↔ ¬a ∧ g := by
  unfold eligible at *
  grind

theorem alone (i a : Prop) : ¬eligible «rabbi-yochanan-b-napacha» i a False := by
  unfold eligible at *
  grind

end Talmud.PrisonPromise

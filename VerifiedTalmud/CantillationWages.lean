import VerifiedTalmud.Catalog

namespace Talmud.CantillationWages
open Catalog

/- SOURCE: Nedarim 37a:3–4.
MODELING: Compare grounds for accepting payment for teaching Scripture. Supervision and teaching accents are separately variable services. -/

def cantillationWages (p : Person) (supervision : Prop) (accents : Prop) :=
 (p=rav ∧ (supervision)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (accents))

theorem contrast (supervision : Prop) (accents : Prop) : cantillationWages «rabbi-yochanan-b-napacha» supervision accents ∧ ¬cantillationWages rav supervision accents ↔ accents ∧ ¬supervision := by
  have ne : rav ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold cantillationWages; grind

theorem intersection (supervision : Prop) (accents : Prop) : (cantillationWages rav supervision accents ↔ cantillationWages «rabbi-yochanan-b-napacha» supervision accents) ↔ (supervision ↔ accents) := by
  have ne : rav ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold cantillationWages; grind

end Talmud.CantillationWages

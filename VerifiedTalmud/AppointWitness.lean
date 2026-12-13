import VerifiedTalmud.Catalog

namespace Talmud.AppointWitness
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 3:8:1–2.
MODELING: Treat a deliberate appointment as curing the personal admission issue only for a direct hearer. Leave other elements of admissibility fixed. -/

def usable (p : Person) (direct formal intended : Prop) := p=«rabbi-yochanan-b-napacha» ∧ direct ∧ (formal ∨ intended)

theorem gap (d f : Prop) : usable «rabbi-yochanan-b-napacha» d f True ∧ ¬usable «rabbi-yochanan-b-napacha» d f False ↔ d ∧ ¬f := by
  unfold usable at *
  grind

theorem joint (f i j : Prop) : usable «rabbi-yochanan-b-napacha» True f i ∧ usable «rabbi-yochanan-b-napacha» True f j ↔ f ∨ (i ∧ j) := by
  unfold usable at *
  grind

end Talmud.AppointWitness

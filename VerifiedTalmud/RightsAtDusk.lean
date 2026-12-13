import VerifiedTalmud.Catalog

namespace Talmud.RightsAtDusk
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 8:1:1–2.
MODELING: For the town’s boundary eruv hold destination and food fixed. Compare Shmuel’s silence argument with Yohanan’s inference from courtyard practice. -/

def eligible (p : Person) day (grant : Prop) :=
 (p=«shmuel-(amora)» ∧ (day)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (day ∧ grant))

theorem contrast day (grant : Prop) : eligible «shmuel-(amora)» day grant ∧ ¬eligible «rabbi-yochanan-b-napacha» day grant ↔ day ∧ ¬grant := by
  have ne : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold eligible; grind

theorem intersection day (grant : Prop) : ¬eligible «shmuel-(amora)» day grant ∧ ¬eligible «rabbi-yochanan-b-napacha» day grant ↔ ¬day := by
  have ne : «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold eligible; grind

end Talmud.RightsAtDusk

import VerifiedTalmud.Catalog

namespace Talmud.ProfessionalException
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:2:5.
MODELING: Keep separate the location-based Sabbath inference and the professional exception reported in Yohanan’s name. These are sufficient conditions for two textual permissions only. -/

def inferences (p : Person) (inside : Prop) (professional : Prop) (sabbath : Prop) (provider : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (inside → sabbath) ∧ (professional → provider)

theorem diagnosingAMissingPermission (inside : Prop) (professional : Prop) (sabbath : Prop) (provider : Prop) : inferences «rabbi-yochanan-b-napacha» inside professional sabbath provider → ¬(sabbath ∧ provider) → ¬inside ∨ ¬professional := by
  unfold inferences at *
  grind

theorem independentExceptions (inside : Prop) (professional : Prop) (provider : Prop) : ¬inside → professional → ((inferences «rabbi-yochanan-b-napacha» inside professional False provider ∧ inferences «rabbi-yochanan-b-napacha» inside professional True provider) ↔ provider) := by
  unfold inferences at *
  grind

end Talmud.ProfessionalException

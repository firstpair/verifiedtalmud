import VerifiedTalmud.Catalog

namespace Talmud.MotiveAndPerformance
open Catalog

/- SOURCE: Horayot 10b:7–8.
MODELING: Isolate the Paschal comparison. Treat ideal intent and excess appetite as alternatives in the described pair. Lakish's objection distinguishes performing the duty from performing it ideally. -/

def idealCase (p : Person) (ate : Prop) (intends : Prop) (ideal : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (ideal ↔ ate ∧ intends)

def performance (p : Person) (ate : Prop) (fulfilled : Prop) := p=«rabbi-shimon-b-lakish» ∧ (fulfilled ↔ ate)

theorem intermediateCategory (ate : Prop) (intends : Prop) (fulfilled : Prop) (ideal : Prop) : idealCase «rabbi-yochanan-b-napacha» ate intends ideal → performance «rabbi-shimon-b-lakish» ate fulfilled → (fulfilled ∧ ¬ideal ↔ ate ∧ ¬intends) := by
  unfold idealCase performance at *
  grind

theorem limitOfTheNegativeInference  : idealCase «rabbi-yochanan-b-napacha» True False False ∧ performance «rabbi-shimon-b-lakish» True True ∧ idealCase «rabbi-yochanan-b-napacha» False False False ∧ performance «rabbi-shimon-b-lakish» False False := by
  unfold idealCase performance at *
  grind

end Talmud.MotiveAndPerformance

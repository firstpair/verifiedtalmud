import VerifiedTalmud.Catalog

namespace Talmud.SeparateSteps
open Catalog

/- SOURCE: Zevachim 30a:10–12.
MODELING: Count a second permitting component or distinct steps with distinct intentions as two alternative grounds for divisibility. Treat Ashi’s answer as conditional in the no-incense case. -/

def answer (p : Person) (incense : Prop) (steps : Prop) (dispute : Prop) := p=«rav-ashi» ∧ (¬incense → dispute → steps)

def split (incense : Prop) (steps : Prop) := incense ∨ steps

theorem divisibilitySurvives (incense : Prop) (steps : Prop) (dispute : Prop) : answer «rav-ashi» incense steps dispute → dispute → split incense steps := by
  unfold answer split at *
  grind

theorem limitOfTheObjection (incense : Prop) (steps : Prop) (dispute : Prop) : dispute → ¬steps → (answer «rav-ashi» incense steps dispute ↔ incense) := by
  unfold answer at *
  grind

end Talmud.SeparateSteps

import VerifiedTalmud.Catalog

namespace Talmud.LaterUse
open Catalog

/- SOURCE: Chullin 15a:3–4.
MODELING: Compare the cook’s permission under Meir and Judah for the two periods. Deliberate cooking is excluded from the affirmative routes modeled here. -/

def laterUse (p : Person) (mistake : Prop) (later : Prop) :=
 (p=«rabbi-meir» ∧ (mistake)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (mistake ∧ later))

theorem contrast (mistake : Prop) (later : Prop) : laterUse «rabbi-meir» mistake later ∧ ¬laterUse «rabbi-yehudah-b-ilai» mistake later ↔ mistake ∧ ¬later := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold laterUse; grind

theorem intersection (mistake : Prop) (later : Prop) : laterUse «rabbi-meir» mistake later ∧ laterUse «rabbi-yehudah-b-ilai» mistake later ↔ mistake ∧ later := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold laterUse; grind

end Talmud.LaterUse

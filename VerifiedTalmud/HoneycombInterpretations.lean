import VerifiedTalmud.Catalog

namespace Talmud.HoneycombInterpretations
open Catalog

/- SOURCE: Sotah 48b:16.
MODELING: Compare Rav's flour description with Rabbi Yehoshua ben Levi's mountain honey description. Distinguish resemblance from material identity. This comparison does not adjudicate Levi's additional interpretation. -/

def firstReading (p : Person) (flour : Prop) (floats : Prop) (resembles : Prop) := p=rav ∧ flour ∧ floats ∧ resembles

def secondReading (p : Person) (honey : Prop) (mountain : Prop) := p=«rabbi-yehoshua-b-levi» ∧ honey ∧ mountain

theorem mutualExclusion (flour : Prop) (floats : Prop) (resembles : Prop) (honey : Prop) (mountain : Prop) : ¬(flour ∧ honey) → firstReading rav flour floats resembles → ¬secondReading «rabbi-yehoshua-b-levi» honey mountain := by
  unfold firstReading secondReading at *
  grind

theorem missingResemblance (flour : Prop) (floats : Prop) (resembles : Prop) (honey : Prop) (mountain : Prop) : flour → floats → ¬honey → (¬firstReading rav flour floats resembles ∧ ¬secondReading «rabbi-yehoshua-b-levi» honey mountain ↔ ¬resembles) := by
  unfold firstReading secondReading at *
  grind

end Talmud.HoneycombInterpretations

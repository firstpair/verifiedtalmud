import VerifiedTalmud.Catalog

namespace Talmud.OutsideBooks
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 10:1:20.
MODELING: Compare Rabbi Akiva's reading clause as illustrated by the given outside works with the distinct limitation on intensive study in the letter-like category. Assume the two examples are disjoint. -/

def warning (p : Person) (outside : Prop) (reading : Prop) := p=Person.akiva ∧ outside ∧ reading

def limitation (letterClass : Prop) (study : Prop) := letterClass ∧ study

theorem separateObjections (outside : Prop) (letterClass : Prop) (reading : Prop) (study : Prop) : ¬(outside ∧ letterClass) → warning Person.akiva outside reading → ¬limitation letterClass study := by
  unfold warning limitation at *
  grind

theorem casualReading (outside : Prop) (letterClass : Prop) (reading : Prop) (study : Prop) : ¬(outside ∧ letterClass) → letterClass → reading → ¬study → ¬warning Person.akiva outside reading ∧ ¬limitation letterClass study := by
  unfold warning limitation at *
  grind

end Talmud.OutsideBooks

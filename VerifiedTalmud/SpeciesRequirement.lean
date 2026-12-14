import VerifiedTalmud.Catalog

namespace Talmud.SpeciesRequirement
open Catalog

/- SOURCE: Sukkah 36b:10–11.
MODELING: Hold ordinary roofing qualifications fixed. Compare Meir's openness with Yehuda's restriction, abstracting from the later objection to the inference. -/

def wide (p : Person) (suitable : Prop) := p=«rabbi-meir» ∧ suitable

def narrow (p : Person) (suitable : Prop) (four : Prop) := p=«rabbi-yehudah-b-ilai» ∧ suitable ∧ four

theorem addedRestriction (suitable : Prop) (four : Prop) : ¬(wide «rabbi-meir» suitable ↔ narrow «rabbi-yehudah-b-ilai» suitable four) ↔ suitable ∧ ¬four := by
  unfold wide narrow at *
  grind

theorem reversalExcluded (suitable : Prop) : ¬wide «rabbi-meir» suitable → ∀ b : Prop, ¬narrow «rabbi-yehudah-b-ilai» suitable b := by
  unfold wide narrow at *
  grind

end Talmud.SpeciesRequirement

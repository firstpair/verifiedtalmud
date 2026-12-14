import VerifiedTalmud.Catalog

namespace Talmud.BothArrangements
open Catalog

/- SOURCE: Eruvin 73b:4–6.
MODELING: In the initial comparison read the two arrangements as alternatives for the Rabbis and cumulative for Meir. Leave omissions of individual participants aside. -/

def meir (p : Person) (courtyard : Prop) (alley : Prop) := p=«rabbi-meir» ∧ courtyard ∧ alley

def other (courtyard : Prop) (alley : Prop) := courtyard ∨ alley

theorem separatingEvidence (courtyard : Prop) (alley : Prop) : ¬(meir «rabbi-meir» courtyard alley ↔ other courtyard alley) ↔ ¬(courtyard ↔ alley) := by
  unfold meir other at *
  grind

theorem forceOfAlso (courtyard : Prop) (alley : Prop) : alley → (meir «rabbi-meir» courtyard alley ∧ other courtyard alley ↔ courtyard) := by
  unfold meir other at *
  grind

end Talmud.BothArrangements

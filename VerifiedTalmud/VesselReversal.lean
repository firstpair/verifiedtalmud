import VerifiedTalmud.Catalog

namespace Talmud.VesselReversal
open Catalog

/- SOURCE: Berakhot 40a:11.
MODELING: Represent the two extreme vessel states in the homily under its first attribution to Zeira. The passage also names Hinena bar Pappa. No general claim about intermediate fullness is needed. -/

def contrast (p : Person) (full : Prop) (physical : Prop) (learning : Prop) := p=«rav-zera» ∧ (physical ↔ ¬full) ∧ (learning ↔ full)

theorem oppositePredictions (full : Prop) (physical : Prop) (learning : Prop) : contrast «rav-zera» full physical learning → (physical ∨ learning) ∧ ¬(physical ∧ learning) := by
  unfold contrast at *
  grind

theorem changingStates (a : Prop) (b c d : Prop) : contrast «rav-zera» False a b → contrast «rav-zera» True c d → (a ↔ d) ∧ (b ↔ c) ∧ ¬(a ↔ c) := by
  unfold contrast at *
  grind

end Talmud.VesselReversal

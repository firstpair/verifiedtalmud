import VerifiedTalmud.Catalog

namespace Talmud.DoubtfulPot
open Catalog

/- SOURCE: Jerusalem Talmud Demai 5:8:11.
MODELING: Zeira’s doubtful classification can coexist with no positive legal effect. Take positive and negative as affirmative evidence on the two sides, not truth complements. -/

def uncertain (p : Person) (positive : Prop) (negative : Prop) := p=«rav-zera» ∧ ¬positive ∧ ¬negative

def noEffect (positive : Prop) := ¬positive

theorem asymmetry (positive : Prop) (negative : Prop) : noEffect positive → (uncertain «rav-zera» positive negative ↔ ¬negative) := by
  unfold uncertain noEffect at *
  grind

theorem mistakenConverse (positive : Prop) (negative : Prop) : uncertain «rav-zera» positive negative → ¬(noEffect positive → negative) := by
  unfold uncertain noEffect at *
  grind

end Talmud.DoubtfulPot

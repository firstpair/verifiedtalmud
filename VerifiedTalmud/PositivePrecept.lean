import VerifiedTalmud.Catalog

namespace Talmud.PositivePrecept
open Catalog

/- SOURCE: Yevamot 60a:7.
MODELING: Ashi attributes the disagreement to extending priestly disqualification to violation of a positive command. Hold all other requirements fixed and separate a sufficient independent ground. -/

def positivePrecept (p : Person) (positive : Prop) (independent : Prop) (extend : Prop) := p=«rav-ashi» ∧ (independent ∨ (positive ∧ extend))

theorem criterion (positive : Prop) (independent : Prop) : positivePrecept «rav-ashi» positive independent True ∧ ¬positivePrecept «rav-ashi» positive independent False ↔ positive ∧ ¬independent := by
  unfold positivePrecept at *
  grind

theorem consequence (positive : Prop) (independent : Prop) : (positivePrecept «rav-ashi» positive independent True ↔ positivePrecept «rav-ashi» positive independent False) ↔ independent ∨ ¬positive := by
  unfold positivePrecept at *
  grind

end Talmud.PositivePrecept

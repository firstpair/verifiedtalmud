import VerifiedTalmud.Catalog

namespace Talmud.MeansOfRemoval
open Catalog

/- SOURCE: Nazir 39b:5–6.
MODELING: Compare Yoshiah with the unqualified Yonatan of this baraita for a nazirite. Other denotes the alternative removal acts listed, with no claims about unmentioned acts. -/

def meansOfRemoval (p : Person) (specified : Prop) (other : Prop) :=
 (p=«rabbi-yoshiah» ∧ (specified ∨ other)) ∨ (p=«rabbi-yonatan» ∧ (specified))

theorem contrast (specified : Prop) (other : Prop) : meansOfRemoval «rabbi-yoshiah» specified other ∧ ¬meansOfRemoval «rabbi-yonatan» specified other ↔ other ∧ ¬specified := by
  have ne : «rabbi-yoshiah» ≠ «rabbi-yonatan» := by decide
  unfold meansOfRemoval; grind

theorem intersection (specified : Prop) (other : Prop) : ¬meansOfRemoval «rabbi-yoshiah» specified other ∧ ¬meansOfRemoval «rabbi-yonatan» specified other ↔ ¬specified ∧ ¬other := by
  have ne : «rabbi-yoshiah» ≠ «rabbi-yonatan» := by decide
  unfold meansOfRemoval; grind

end Talmud.MeansOfRemoval

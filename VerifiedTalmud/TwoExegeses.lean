import VerifiedTalmud.Catalog

namespace Talmud.TwoExegeses
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 6:2:2.
MODELING: Ishmael’s taking analogy and the alternative related by Abun bar Bisna agree on stage equivalence but invite different ancestry inferences. Test Haggai’s proposed extension separately. -/

def twoExegeses (p : Person) (analog : Prop) (stage : Prop) (transfer : Prop) (status : Prop) := p=«rabbi-yishmael-b-elisha» ∧ ((analog → stage) ∧ (analog → transfer → status))

theorem criterion (transfer : Prop) : twoExegeses «rabbi-yishmael-b-elisha» True True transfer False ↔ ¬transfer := by
  unfold twoExegeses at *
  grind

theorem consequence : twoExegeses «rabbi-yishmael-b-elisha» True True False True ∧ twoExegeses «rabbi-yishmael-b-elisha» True True False False := by
  unfold twoExegeses at *
  grind

end Talmud.TwoExegeses

import VerifiedTalmud.Catalog

namespace Talmud.PreventedPerformance
open Catalog

/- SOURCE: Shabbat 63a:20.
MODELING: Compare actual performance with Ami's additional credit for frustrated intention, restricting attention to these two grounds. -/

def credited (p : Person) (planned : Prop) (prevented : Prop) (done : Prop) := p=«rabbi-ammi» ∧ (done ∨ (planned ∧ prevented))

theorem excessOverPerformance (planned : Prop) (prevented : Prop) (done : Prop) : ¬(credited «rabbi-ammi» planned prevented done ↔ done) ↔ planned ∧ prevented ∧ ¬done := by
  unfold credited at *
  grind

theorem evidenceOfIntention (planned : Prop) (prevented : Prop) (done : Prop) : prevented → ¬done → (credited «rabbi-ammi» planned prevented done ↔ planned) := by
  unfold credited at *
  grind

end Talmud.PreventedPerformance

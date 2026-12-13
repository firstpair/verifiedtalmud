import VerifiedTalmud.Catalog

namespace Talmud.DreamSources
open Catalog

/- SOURCE: Berakhot 55b:15.
MODELING: Reconstruct Rava’s resolution as two disjoint source hypotheses for the passages. Leave dreams without either classification undecided. -/

def reading (p : Person) (angel : Prop) (demon : Prop) (trueReport : Prop) := p=rava ∧ (angel → trueReport) ∧ (demon → ¬trueReport)

theorem disjointCauses (angel : Prop) (demon : Prop) (trueReport : Prop) : reading rava angel demon trueReport → ¬(angel ∧ demon) := by
  unfold reading at *
  grind

theorem undeterminedReports (angel : Prop) (demon : Prop) : reading rava angel demon True ∧ reading rava angel demon False ↔ ¬angel ∧ ¬demon := by
  unfold reading at *
  grind

end Talmud.DreamSources

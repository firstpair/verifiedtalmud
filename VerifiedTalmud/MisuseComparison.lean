import VerifiedTalmud.Catalog

namespace Talmud.MisuseComparison
open Catalog

/- SOURCE: Keritot 15b:12–15.
MODELING: Model Akiva's distinction as a restriction on the proposed analogy. Extra agency liability and aggregation over time are possible distinguishing features. The target ruling remains open. -/

def transfer (p : Person) (extraAgency : Prop) (longSpan : Prop) (sourceMany : Prop) (targetMany : Prop) := p=Person.akiva ∧ (sourceMany ∧ ¬extraAgency ∧ ¬longSpan → targetMany)

theorem counterexampleSpace (extraAgency : Prop) (longSpan : Prop) (sourceMany : Prop) : sourceMany → (transfer Person.akiva extraAgency longSpan sourceMany False ↔ extraAgency ∨ longSpan) := by
  unfold transfer at *
  grind

theorem noOppositeRuling (longSpan : Prop) (sourceMany : Prop) : longSpan → transfer Person.akiva False longSpan sourceMany True ∧ transfer Person.akiva False longSpan sourceMany False := by
  unfold transfer at *
  grind

end Talmud.MisuseComparison

import VerifiedTalmud.Catalog

namespace Talmud.OverridingLiability
open Catalog

/- SOURCE: Bava Kamma 71a:10–11.
MODELING: Use Ashi's distinction between an underlying monetary claim and enforceability. To isolate his reply assume the same claim without the overriding consideration in the agency case. -/

def reply (p : Person) (underlying : Prop) (overrideRule : Prop) (direct : Prop) (agent : Prop) := p=«rav-ashi» ∧ (direct ↔ underlying ∧ ¬overrideRule) ∧ (agent ↔ underlying)

theorem asymmetryExplained (underlying : Prop) (overrideRule : Prop) (direct : Prop) (agent : Prop) : reply «rav-ashi» underlying overrideRule direct agent → (agent ∧ ¬direct ↔ underlying ∧ overrideRule) := by
  unfold reply at *
  grind

theorem noReverseAsymmetry (underlying : Prop) (overrideRule : Prop) (direct : Prop) (agent : Prop) : reply «rav-ashi» underlying overrideRule direct agent → (direct → agent) ∧ (¬direct ∧ ¬agent → ¬underlying) := by
  unfold reply at *
  grind

end Talmud.OverridingLiability

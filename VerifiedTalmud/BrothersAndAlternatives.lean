import VerifiedTalmud.Catalog

namespace Talmud.BrothersAndAlternatives
open Catalog

/- SOURCE: Yevamot 83b:8.
MODELING: Rava distinguishes two tests according to whether brothers exist. Disqualify and require mark relevance of the respective questions, not their answers. -/

def questions (p : Person) (brothers : Prop) (disqualify : Prop) (require : Prop) := p=rava ∧ (disqualify ↔ brothers) ∧ (require ↔ ¬brothers)

theorem disjointTests (brothers : Prop) (disqualify : Prop) (require : Prop) : questions rava brothers disqualify require → (disqualify ∨ require) ∧ ¬(disqualify ∧ require) := by
  unfold questions at *
  grind

theorem comparisonAcrossFamilies (brothers : Prop) (disqualify : Prop) (require : Prop) : questions rava brothers disqualify require → ∀ b d r : Prop, questions rava b d r → disqualify → r → ¬(brothers ↔ b) := by
  unfold questions at *
  grind

end Talmud.BrothersAndAlternatives

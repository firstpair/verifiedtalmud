import VerifiedTalmud.Catalog

namespace Talmud.PublicRollingInterpretation
open Catalog

/- SOURCE: Yoma 70a:3.
MODELING: Use Sheshet’s rule in the proposed choice between reading from this scroll and reciting from memory. Assume a reading must occur by one of these routes. -/

def rule (p : Person) (crowd : Prop) (requiresRoll : Prop) (readScroll : Prop) := p=«rav-sheshet» ∧ (crowd → requiresRoll → ¬readScroll)

theorem oralNecessity (crowd : Prop) (requiresRoll : Prop) (readScroll : Prop) (oral : Prop) : rule «rav-sheshet» crowd requiresRoll readScroll → crowd → requiresRoll → readScroll ∨ oral → oral ∧ ¬readScroll := by
  unfold rule at *
  grind

theorem testingNecessity (crowd : Prop) (requiresRoll : Prop) (readScroll : Prop) (oral : Prop) : rule «rav-sheshet» crowd requiresRoll readScroll → crowd → ¬oral → readScroll ∨ oral → ¬requiresRoll := by
  unfold rule at *
  grind

end Talmud.PublicRollingInterpretation

import VerifiedTalmud.Catalog

namespace Talmud.DecisionImpliesDispute
open Catalog

/- SOURCE: Shabbat 136a:10–13.
MODELING: Shmuel’s endorsement conveys adoption. The move to disagreement depends separately on the Gemara’s convention about explicit rulings. -/

def ruling (p : Person) (explicitRuling : Prop) (adopted : Prop) := p=«shmuel-(amora)» ∧ explicitRuling ∧ adopted

theorem bothDilemmas (explicitRuling : Prop) (dispute : Prop) (adopted : Prop) : ruling «shmuel-(amora)» explicitRuling adopted → (explicitRuling → dispute) → dispute ∧ adopted := by
  unfold ruling at *
  grind

theorem conventionEssential (explicitRuling : Prop) (dispute : Prop) (adopted : Prop) : ruling «shmuel-(amora)» explicitRuling adopted → (¬dispute ↔ ¬(explicitRuling → dispute)) := by
  unfold ruling at *
  grind

end Talmud.DecisionImpliesDispute

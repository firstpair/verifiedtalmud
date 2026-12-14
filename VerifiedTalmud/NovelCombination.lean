import VerifiedTalmud.Catalog

namespace Talmud.NovelCombination
open Catalog

/- SOURCE: Nazir 37a:12–15.
MODELING: Restrict the distinction to the two processes cited in the response about meat and milk. Mixed includes long soaking. No practical dietary advice. -/

def restriction (mixed : Prop) (cooked : Prop) (barred : Prop) := barred ↔ mixed ∧ cooked

def simple (mixed : Prop) (barred : Prop) := barred ↔ mixed

theorem distinctiveProcess (mixed : Prop) (cooked : Prop) (barred : Prop) : ¬(restriction mixed cooked barred ↔ simple mixed barred) ↔ mixed ∧ ¬cooked := by
  unfold restriction simple at *
  grind

theorem dependenceOnProcess (mixed : Prop) (cooked : Prop) (barred : Prop) : mixed → restriction mixed cooked barred → ∀ b : Prop, restriction mixed (¬cooked) b → ¬(b ↔ barred) := by
  unfold restriction at *
  grind

end Talmud.NovelCombination

import VerifiedTalmud.Catalog

namespace Talmud.SeasonalPortents
open Catalog

/- SOURCE: Eruvin 56a:11.
MODELING: Treat Samuel’s portents as textual implications only. The two new-moon hours qualify both. Spring and winter indicate Jupiter at the respective transition. -/

def claim (p : Person) (moon : Prop) (jupiter : Prop) (spring : Prop) (winter : Prop) (trees : Prop) (seeds : Prop) := p=«shmuel-(amora)» ∧ (moon ∨ jupiter → (spring → trees) ∧ (winter → seeds))

theorem missingEffect (moon : Prop) (jupiter : Prop) (spring : Prop) (winter : Prop) (trees : Prop) (seeds : Prop) : claim «shmuel-(amora)» moon jupiter spring winter trees seeds → (spring ∧ ¬trees) ∨ (winter ∧ ¬seeds) → ¬moon ∧ ¬jupiter := by
  unfold claim at *
  grind

theorem doublePrediction (moon : Prop) (jupiter : Prop) (spring : Prop) (winter : Prop) (trees : Prop) (seeds : Prop) : spring → winter → moon ∨ jupiter → (claim «shmuel-(amora)» moon jupiter spring winter trees seeds ↔ trees ∧ seeds) := by
  unfold claim at *
  grind

end Talmud.SeasonalPortents

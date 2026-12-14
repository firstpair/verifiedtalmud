import VerifiedTalmud.Catalog

namespace Talmud.PreparedFragments
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 8:4:3.
MODELING: Use Samuel's preparation condition with the separate discarded-fragment exclusion. No general assumption that preparation alone suffices. -/

def conditionRule (p : Person) (prepared : Prop) (move : Prop) := p=«shmuel-(amora)» ∧ (move → prepared)

def disposal (discarded : Prop) (move : Prop) := discarded → ¬move

theorem necessaryPair (prepared : Prop) (discarded : Prop) (move : Prop) : conditionRule «shmuel-(amora)» prepared move → disposal discarded move → move → prepared ∧ ¬discarded := by
  unfold conditionRule disposal at *
  grind

theorem noPositiveInference (prepared : Prop) (discarded : Prop) : prepared → ¬discarded → ∀ b : Prop, conditionRule «shmuel-(amora)» prepared b ∧ disposal discarded b := by
  unfold conditionRule disposal at *
  grind

end Talmud.PreparedFragments

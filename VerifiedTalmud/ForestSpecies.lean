import VerifiedTalmud.Catalog

namespace Talmud.ForestSpecies
open Catalog

/- SOURCE: Chullin 80a:18–19.
MODELING: Huna bar Hiyya limits the disagreement to the wild ox. Variables record whether each kind counts as domestic. -/

def rabbis (goats : Prop) (ox : Prop) := goats ∧ ox

def yose (p : Person) (goats : Prop) (ox : Prop) := p=«rabbi-yose-b-chalafta» ∧ goats ∧ ¬ox

theorem commonClassification (goats : Prop) (ox : Prop) : rabbis goats ox ∨ yose «rabbi-yose-b-chalafta» goats ox ↔ goats := by
  unfold rabbis yose at *
  grind

theorem disputedInference (goats : Prop) (ox : Prop) : yose «rabbi-yose-b-chalafta» goats ox → ¬(goats → ox) := by
  unfold yose at *
  grind

end Talmud.ForestSpecies

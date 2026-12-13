import VerifiedTalmud.Catalog

namespace Talmud.StudyAndStanding
open Catalog

/- SOURCE: Kiddushin 33b:14.
MODELING: Elazar bars rising during study. Abaye censures following that ruling. Censure and prohibition remain distinct. -/

def ban (p : Person) (studying : Prop) (stands : Prop) := p=«rabbi-elazar-b-pedat» ∧ (studying → ¬stands)

def reaction (p : Person) (studying : Prop) (stands : Prop) (censured : Prop) := p=abaye ∧ (studying → ¬stands → censured)

theorem costOfCompliance (studying : Prop) (stands : Prop) (censured : Prop) : ban «rabbi-elazar-b-pedat» studying stands → reaction abaye studying stands censured → studying → censured := by
  unfold ban reaction at *
  grind

theorem avoidanceConflict (studying : Prop) (stands : Prop) (censured : Prop) : reaction abaye studying stands censured → ¬censured → studying → stands ∧ ¬ban «rabbi-elazar-b-pedat» studying stands := by
  unfold ban reaction at *
  grind

end Talmud.StudyAndStanding

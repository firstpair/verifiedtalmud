import VerifiedTalmud.Catalog

namespace Talmud.BarrelInterpretations
open Catalog

/- SOURCE: Berakhot 56a:13.
MODELING: Treat the same dream’s two interpretations as opposite predictions about the same merchandise. The subjects index recipients, not speakers or outcomes. -/

def first (p : Person) (demand : Prop) (ruin : Prop) := p=abaye ∧ demand ∧ ¬ruin

def second (p : Person) (demand : Prop) (ruin : Prop) := p=rava ∧ ruin ∧ ¬demand

theorem noUniformResponse (demand : Prop) (ruin : Prop) : first abaye demand ruin → ¬second rava demand ruin := by
  unfold first second at *
  grind

theorem forcedChanges (demand : Prop) (ruin : Prop) : first abaye demand ruin → ∀ x y : Prop, second rava x y ↔ (x ↔ ¬demand) ∧ (y ↔ ¬ruin) := by
  unfold first second at *
  grind

end Talmud.BarrelInterpretations

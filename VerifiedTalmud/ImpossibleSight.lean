import VerifiedTalmud.Catalog

namespace Talmud.ImpossibleSight
open Catalog

/- SOURCE: Shevuot 29a:8–9.
MODELING: Use the public literal reading of the camel phrase and compare it with the private renaming suggestion. Bound means the consequent of Rava's conditional wording is triggered, not that an oath is valid. -/

def claim (p : Person) (seen : Prop) := p=abaye ∧ seen

def condition (p : Person) (seen : Prop) (bound : Prop) := p=rava ∧ (bound ↔ ¬seen)

theorem linkBetweenReadings (seen : Prop) (bound : Prop) : condition rava seen bound → (bound ↔ ¬claim abaye seen) := by
  unfold claim condition at *
  grind

theorem namingMatters (seen : Prop) (bound : Prop) : condition rava seen bound → ∀ b : Prop, condition rava (¬seen) b → (b ↔ ¬bound) := by
  unfold condition at *
  grind

end Talmud.ImpossibleSight

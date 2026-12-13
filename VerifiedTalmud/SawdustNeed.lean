import VerifiedTalmud.Catalog

namespace Talmud.SawdustNeed
open Catalog

/- SOURCE: Moed Katan 12b:14.
MODELING: Rav’s permission and Abaye’s criticism. Evaluate permission separately from censure, for the stated minor need. -/

def leave (p : Person) (minorNeed : Prop) (permit : Prop) := p=rav ∧ (minorNeed → permit)

def reaction (p : Person) (minorNeed : Prop) (censure : Prop) := p=abaye ∧ (minorNeed → censure)

theorem jointReading (minorNeed : Prop) (permit : Prop) (censure : Prop) : leave rav minorNeed permit → reaction abaye minorNeed censure → minorNeed → ¬(censure → ¬permit) := by
  unfold leave reaction at *
  grind

theorem nonidentification (minorNeed : Prop) (censure : Prop) : reaction abaye minorNeed censure → minorNeed → leave rav minorNeed True ∧ ¬leave rav minorNeed False := by
  unfold leave reaction at *
  grind

end Talmud.SawdustNeed

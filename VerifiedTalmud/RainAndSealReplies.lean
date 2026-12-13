import VerifiedTalmud.Catalog

namespace Talmud.RainAndSealReplies
open Catalog

/- SOURCE: Taanit 4a:11–13.
MODELING: Berekhyah contrasts occasional desirability with constant desirability. The following image similarly replaces intermittent visibility with constant visibility. Compare the paired qualities in two arbitrary situations, without treating one image as the other. -/

def firstLoss (p : Person) (rainWanted : Prop) := p=«rabbi-berekhyah» ∧ ¬rainWanted

def secondLoss (sealVisible : Prop) := ¬sealVisible

def joint (rainWanted : Prop) (sealVisible : Prop) := rainWanted ∧ sealVisible

theorem separateImprovements (rainWanted : Prop) (sealVisible : Prop) : ¬(firstLoss «rabbi-berekhyah» rainWanted ↔ secondLoss sealVisible) ↔ ¬(rainWanted ↔ sealVisible) := by
  unfold firstLoss secondLoss at *
  grind

theorem oneChangeCanFallShort (rainWanted : Prop) (sealVisible : Prop) : firstLoss «rabbi-berekhyah» rainWanted → (¬joint True sealVisible ↔ secondLoss sealVisible) := by
  unfold firstLoss secondLoss joint at *
  grind

end Talmud.RainAndSealReplies

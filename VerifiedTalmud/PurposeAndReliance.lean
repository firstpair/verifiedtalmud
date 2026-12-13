import VerifiedTalmud.Catalog

namespace Talmud.PurposeAndReliance
open Catalog

/- SOURCE: Shabbat 66b:1.
MODELING: Contrast intended and actual reliance with mere gait alignment. Compare a two-factor classifier with either single-factor shortcut, leaving unreported combinations hypothetical. -/

def both (supportPurpose : Prop) (relies : Prop) (qualifies : Prop) := qualifies ↔ supportPurpose ∧ relies

def purpose (supportPurpose : Prop) (qualifies : Prop) := qualifies ↔ supportPurpose

def actual (relies : Prop) (qualifies : Prop) := qualifies ↔ relies

theorem reportedAgreement (supportPurpose : Prop) (relies : Prop) (qualifies : Prop) : (supportPurpose ↔ relies) → both supportPurpose relies qualifies → purpose supportPurpose qualifies ∧ actual relies qualifies := by
  unfold both purpose actual at *
  grind

theorem discriminatingInputs (supportPurpose : Prop) (relies : Prop) (qualifies : Prop) : ¬(supportPurpose ↔ relies) → both supportPurpose relies qualifies → ¬qualifies ∧ ¬(purpose supportPurpose qualifies ↔ actual relies qualifies) := by
  unfold both purpose actual at *
  grind

end Talmud.PurposeAndReliance

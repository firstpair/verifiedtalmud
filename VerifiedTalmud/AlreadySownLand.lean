import VerifiedTalmud.Catalog

namespace Talmud.AlreadySownLand
open Catalog

/- SOURCE: Jerusalem Talmud Demai 6:1:6.
MODELING: Test the explanation that an accommodation for the receiver is intended to prevent land from lying fallow. Use lack of sowing and risk of abandonment as necessary conditions for this rationale only. -/

def rationale (already : Prop) (abandonment : Prop) (exception : Prop) := exception → ¬already ∧ abandonment

theorem harvestContrast (already : Prop) (abandonment : Prop) (exception : Prop) : already → abandonment → rationale already abandonment exception → ¬exception := by
  unfold rationale at *
  grind

theorem whatExtendingItRequires (already : Prop) (abandonment : Prop) (exception : Prop) : exception → abandonment → (rationale already abandonment exception ↔ ¬already) := by
  unfold rationale at *
  grind

end Talmud.AlreadySownLand

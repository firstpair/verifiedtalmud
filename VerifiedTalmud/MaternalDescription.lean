import VerifiedTalmud.Catalog

namespace Talmud.MaternalDescription
open Catalog

/- SOURCE: Kiddushin 68b:3–5.
MODELING: Shimon bar Yoḥai’s maternal distinction concerns the description your son. The reply separates this from both fitness and mamzer status. -/

def maternalDescription (p : Person) (mother : Prop) (called : Prop) (fit : Prop) (mamzer : Prop) := p=«shimon-bar-yochai» ∧ ((called ↔ mother) ∧ (mamzer → ¬fit))

theorem criterion (mother : Prop) : maternalDescription «shimon-bar-yochai» mother True False False ↔ mother := by
  unfold maternalDescription at *
  grind

theorem consequence : maternalDescription «shimon-bar-yochai» True True False True ∧ maternalDescription «shimon-bar-yochai» True True False False := by
  unfold maternalDescription at *
  grind

end Talmud.MaternalDescription

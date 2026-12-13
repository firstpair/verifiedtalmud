import VerifiedTalmud.Catalog

namespace Talmud.SilenceAndAwareness
open Catalog

/- SOURCE: Shabbat 148b:2.
MODELING: Model the rationale for withholding ineffective protest assuming it would only supply knowledge, leaving conduct unchanged. No inference of permission from silence. -/

def inadvertent (conduct : Prop) (known : Prop) (permitted : Prop) := conduct ∧ ¬known ∧ ¬permitted

def deliberate (conduct : Prop) (known : Prop) (protest : Prop) (permitted : Prop) := conduct ∧ (known ∨ protest) ∧ ¬permitted

theorem effectOfWarning (conduct : Prop) (known : Prop) (protest : Prop) (permitted : Prop) : inadvertent conduct known permitted → (deliberate conduct known protest permitted ↔ protest) := by
  unfold inadvertent deliberate at *
  grind

theorem silenceCannotCertifyPermission (conduct : Prop) (known : Prop) (protest : Prop) (permitted : Prop) : conduct → ¬known → ¬protest → ¬permitted → inadvertent conduct known permitted ∧ ¬deliberate conduct known protest permitted := by
  unfold inadvertent deliberate at *
  grind

end Talmud.SilenceAndAwareness

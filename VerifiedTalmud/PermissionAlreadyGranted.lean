import VerifiedTalmud.Catalog

namespace Talmud.PermissionAlreadyGranted
open Catalog

/- SOURCE: Ketubot 23a:12–13.
MODELING: Compare preservation of a prior permission with a literal marriage requirement. Inconclusive testimony does not dislodge it. Adverse testimony here means the stronger kind specified in the baraita. -/

def retained (allowed : Prop) (adverse : Prop) := allowed ∧ ¬adverse

def literal (married : Prop) (adverse : Prop) := married ∧ ¬adverse

theorem preciseExtension (allowed : Prop) (married : Prop) (adverse : Prop) : (married → allowed) → (¬(retained allowed adverse ↔ literal married adverse) ↔ allowed ∧ ¬married ∧ ¬adverse) := by
  unfold retained literal at *
  grind

theorem evidenceDistinction (allowed : Prop) (adverse : Prop) (unsure : Prop) : allowed → (retained allowed adverse ∧ ¬retained allowed (adverse ∨ unsure) ↔ unsure ∧ ¬adverse) := by
  unfold retained at *
  grind

end Talmud.PermissionAlreadyGranted

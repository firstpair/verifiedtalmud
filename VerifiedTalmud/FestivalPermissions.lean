import VerifiedTalmud.Catalog

namespace Talmud.FestivalPermissions
open Catalog
set_option autoImplicit false

def preparation (f c m : Prop) := (f ∨ (¬c ∧ ¬m))

theorem difference (c m : Prop) : (preparation True c m ∧ ¬preparation False c m) ↔ c ∨ m := by
  unfold preparation at *
  grind

theorem split (f c m : Prop) : preparation f c m ↔ preparation f c False ∧ preparation f False m := by
  unfold preparation at *
  grind

end Talmud.FestivalPermissions

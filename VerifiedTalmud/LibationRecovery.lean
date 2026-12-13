import VerifiedTalmud.Catalog

namespace Talmud.LibationRecovery
open Catalog
set_option autoImplicit false

def possible (a c m : Prop) := ((m → a) ∧ (c → ¬m))

theorem available (a c : Prop) : possible a c True ↔ a ∧ ¬c := by
  unfold possible at *
  grind

theorem survives (c : Prop) : (possible True c True ↔ ¬c) ∧ possible True c False ∧ ¬ possible False c True := by
  unfold possible at *
  grind

end Talmud.LibationRecovery

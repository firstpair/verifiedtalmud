import VerifiedTalmud.Catalog

namespace Talmud.PermissionUnderDosa
open Catalog
set_option autoImplicit false

def evidence (c a d : Prop) := ((c → a) ∧ (d → c))

theorem implication (c a d : Prop) (x : evidence c a d) (k : d) : a ∧ c := by
  unfold evidence at *
  grind

theorem scope (a : Prop) : evidence False a False ∧ (a → evidence True a True) := by
  unfold evidence at *
  grind

end Talmud.PermissionUnderDosa

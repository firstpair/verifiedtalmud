import VerifiedTalmud.Catalog

namespace Talmud.FirstRelease
open Catalog
set_option autoImplicit false

def safe (h m : Nat) (r : Prop) := (r ∨ h<m)

theorem both (h m : Nat) : (safe h m True ∧ safe h m False) ↔ h<m := by
  unfold safe at *
  grind

theorem risk (h m d : Nat) (x : safe h m False) : safe (h+d) m False ↔ d<m-h := by
  unfold safe at *
  grind

end Talmud.FirstRelease

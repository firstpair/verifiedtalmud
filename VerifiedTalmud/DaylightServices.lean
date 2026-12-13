import VerifiedTalmud.Catalog

namespace Talmud.DaylightServices
open Catalog
set_option autoImplicit false

def day (s e t : Nat) := s≤t ∧ t<e

theorem combine (s e u v : Nat) (h : day s e u) (j : day s e v) : day s e (min u v) ∧ day s e (max u v) := by
  unfold day at *
  grind

theorem delay (s e u k : Nat) (h : day s e u) : day s e (u+k) ↔ k<e-u := by
  unfold day at *
  grind

end Talmud.DaylightServices

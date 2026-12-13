import VerifiedTalmud.Catalog

namespace Talmud.WorkerRenunciation
open Catalog
set_option autoImplicit false

def renounce (c d : Prop) := (c ∧ d)

theorem pair (c d : Prop) (x : renounce c d) : renounce d c ∧ ¬renounce c False := by
  unfold renounce at *
  grind

theorem grouped (c d e : Prop) : (renounce c d ∧ renounce d e) ↔ renounce c e ∧ d := by
  unfold renounce at *
  grind

end Talmud.WorkerRenunciation

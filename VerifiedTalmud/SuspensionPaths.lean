import VerifiedTalmud.Catalog

namespace Talmud.SuspensionPaths
open Catalog
set_option autoImplicit false

def pending (p : Person) (d t : Nat) := p=«shimon-b-azzai» ∧ (1≤d ∧ d≤3 ∧ t<d)

theorem distinguishing (d t : Nat) (x : pending «shimon-b-azzai» d t) (y : t≥2) : d=3 ∧ t=2 := by
  unfold pending at *
  grind

theorem options (t : Nat) : (pending «shimon-b-azzai» 1 t ∨ pending «shimon-b-azzai» 2 t ∨ pending «shimon-b-azzai» 3 t) ↔ t<3 := by
  unfold pending at *
  grind

end Talmud.SuspensionPaths

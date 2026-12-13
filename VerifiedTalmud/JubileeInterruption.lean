import VerifiedTalmud.Catalog

namespace Talmud.JubileeInterruption
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:2:8.
MODELING: Jeremiah’s examples. Contrast actual duration with the ordinary six-year term curtailed by intervening Jubilee. Do not settle the contractual duration dispute. -/

def release (p : Person) (jubilee : Nat) (served : Nat) := p=«rabbi-yirmeyah» ∧ served≤jubilee ∧ served≤6 ∧ (served=jubilee ∨ served=6)

theorem forcedShortening (jubilee : Nat) (served : Nat) : release «rabbi-yirmeyah» jubilee served → (served<6 ↔ jubilee<6) := by
  unfold release at *
  grind

theorem examplesRecoverCause (jubilee : Nat) (served : Nat) : release «rabbi-yirmeyah» jubilee served → (served=2 ∨ served=3) → jubilee=served := by
  unfold release at *
  grind

end Talmud.JubileeInterruption

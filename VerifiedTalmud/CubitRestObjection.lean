import VerifiedTalmud.Catalog

namespace Talmud.CubitRestObjection
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:1:11.
MODELING: Model Hisda’s objection to Ben Azzai with unit cubit steps and an uninterrupted threshold of four. Do not turn the challenge into an accepted ruling. -/

def steps (p : Person) (segments : Nat) (longest : Nat) (total : Nat) := p=«shimon-b-azzai» ∧ total=segments ∧ longest≤1

def threshold (longest : Nat) := longest≥4

theorem longWalk (segments : Nat) (longest : Nat) (total : Nat) : steps «shimon-b-azzai» segments longest total → total≥4 → segments≥4 ∧ ¬threshold longest := by
  unfold steps threshold at *
  grind

theorem gapQuantified (segments : Nat) (longest : Nat) (total : Nat) : steps «shimon-b-azzai» segments longest total → 4≤total → 3≤total-longest := by
  unfold steps at *
  grind

end Talmud.CubitRestObjection

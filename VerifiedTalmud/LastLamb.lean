import VerifiedTalmud.Catalog

namespace Talmud.LastLamb
open Catalog

/- SOURCE: Bekhorot 60a:2–3.
MODELING: Test the explanation for nineteen lambs with one left after two streams. Do not count that lamb twice. -/

def account (left : Nat) (right : Nat) (remaining : Nat) := left+right+remaining=19 ∧ remaining=1

def possible (left : Nat) (right : Nat) (remaining : Nat) := left+remaining=10 ∧ right+remaining=10

theorem uniqueSplit (left : Nat) (right : Nat) (remaining : Nat) : account left right remaining → (possible left right remaining ↔ left=right) := by
  unfold account possible at *
  grind

theorem noSimultaneousCompletion (left : Nat) (right : Nat) (remaining : Nat) : account left right remaining → ∀ x y : Nat, x+y=remaining → ¬(left+x≥10 ∧ right+y≥10) := by
  unfold account at *
  grind

end Talmud.LastLamb

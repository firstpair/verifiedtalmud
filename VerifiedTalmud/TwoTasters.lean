import VerifiedTalmud.Catalog

namespace Talmud.TwoTasters
open Catalog

/- SOURCE: Nedarim 66b:2–3.
MODELING: Assume tasting by both is required. Distinguish each person’s repeated tastings from first participation. No conclusion is drawn about eventual release. -/

def twoTasters (p : Person) (judah : Nat) (shimon : Nat) :=
 (p=«rabbi-yehudah-b-ilai» ∧ (0<judah)) ∨ (p=«shimon-bar-yochai» ∧ (0<shimon))

theorem contrast (judah : Nat) (shimon : Nat) : (twoTasters «rabbi-yehudah-b-ilai» judah shimon ∧ ¬twoTasters «shimon-bar-yochai» judah shimon) → ¬(twoTasters «rabbi-yehudah-b-ilai» (judah+1) shimon ∧ twoTasters «shimon-bar-yochai» (judah+1) shimon) := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold twoTasters; grind

theorem intersection (judah : Nat) (shimon : Nat) : judah+shimon=2 → (twoTasters «rabbi-yehudah-b-ilai» judah shimon ∧ twoTasters «shimon-bar-yochai» judah shimon ↔ judah=1 ∧ shimon=1) := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold twoTasters; grind

end Talmud.TwoTasters

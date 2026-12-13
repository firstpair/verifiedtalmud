import VerifiedTalmud.Catalog

namespace Talmud.ReplacementExposure
open Catalog

/- SOURCE: Bava Kamma 74b:15.
MODELING: Shimon conditions the special fourfold or fivefold payment on replacement responsibility. Count only this payment, for positive valuations. -/

def charge (p : Person) (value : Nat) (due : Nat) (liable : Prop) := p=«shimon-bar-yochai» ∧ ((liable ∧ (due=4*value ∨ due=5*value)) ∨ (¬liable ∧ due=0))

theorem recoverResponsibility (value : Nat) (due : Nat) (liable : Prop) : charge «shimon-bar-yochai» value due liable → 0<value → (liable ↔ 0<due) := by
  unfold charge at *
  grind

theorem detectUpperScale (value : Nat) (due : Nat) (liable : Prop) : charge «shimon-bar-yochai» value due liable → due>4*value → liable ∧ due=5*value := by
  unfold charge at *
  grind

end Talmud.ReplacementExposure

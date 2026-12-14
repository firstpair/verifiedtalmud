import VerifiedTalmud.Catalog

namespace Talmud.LimbEstimate
open Catalog

/- SOURCE: Arakhin 20a:16–18.
MODELING: Contrast the pledger's assessed value according to Meir with no liability under the Rabbis. Ignore any other debts. -/

def substitution (p : Person) (value : Nat) (due : Nat) := p=«rabbi-meir» ∧ due=value

def nothing (due : Nat) := due=0

theorem distinguishingValuations (value : Nat) (due : Nat) : substitution «rabbi-meir» value due → (¬nothing due ↔ 0<value) := by
  unfold substitution nothing at *
  grind

theorem aggregatingValuations (value : Nat) (due : Nat) : substitution «rabbi-meir» value due → ∀ x y : Nat, substitution «rabbi-meir» x y → (due+y=0 ↔ value=0 ∧ x=0) := by
  unfold substitution at *
  grind

end Talmud.LimbEstimate

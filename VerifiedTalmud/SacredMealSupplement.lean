import VerifiedTalmud.Catalog

namespace Talmud.SacredMealSupplement
open Catalog

/- SOURCE: Temurah 23a:7–9.
MODELING: Formalize the contrast used by Mesharshiyya as an illustrative capacity model. Limit is the target of satiety and surplus above it represents excessive eating. No numerical threshold is stated in the source. -/

def small (p : Person) (portion : Nat) (limit : Nat) := p=«rav-mesharshiya» ∧ portion<limit

def target (portion : Nat) (supplement : Nat) (limit : Nat) := portion+supplement=limit

theorem necessarySupplement (portion : Nat) (supplement : Nat) (limit : Nat) : small «rav-mesharshiya» portion limit → (target portion supplement limit ↔ supplement=limit-portion ∧ 0<supplement) := by
  unfold small target at *
  grind

theorem excessiveSupplement (portion : Nat) (supplement : Nat) (limit : Nat) : ¬small «rav-mesharshiya» portion limit → 0<supplement → limit<portion+supplement ∧ ¬target portion supplement limit := by
  unfold small target at *
  grind

end Talmud.SacredMealSupplement

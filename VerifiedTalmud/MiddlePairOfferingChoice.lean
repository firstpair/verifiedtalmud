import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Horayot 3:2:11. The final comparison contrasts treating four portions as half olives or whole olives.
MODEL: Use the two procedures described, pairing the ends or covering the middle pair first. Keep the two interpretations as alternatives without attaching an uncertain Yose identity.
-/
namespace Talmud.MiddlePairOfferingChoice
open Catalog

def test (f m : Prop) (n : Nat) := (f ∧ ((m ∧ n=3) ∨ (¬m ∧ n=2))) ∨ (¬f ∧ ((m ∧ n=1) ∨ (¬m ∧ n=2)))

theorem criterion (m : Prop) (x y : Nat) (p : test True m x) (q : test False m y) :
    x+y=4 ∧ (x=y ↔ ¬m) := by
  simp [test] at * <;> grind

theorem boundary (f : Prop) (x y : Nat) (p : test f True x) (q : test f False y) :
    (x<y ↔ ¬f) ∧ (y<x ↔ f) := by
  simp [test] at * <;> grind

end Talmud.MiddlePairOfferingChoice

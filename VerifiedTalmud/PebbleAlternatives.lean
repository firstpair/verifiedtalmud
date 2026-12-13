import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 18b:11-13. Rava asks whether repeated incidents change pebble liability. The hopping example also permits a first-incident dispute.
MODEL: Compare promotion after repeated events with a full-from-outset alternative. Count amounts in half-units. No resolution of the dilemma.
-/
namespace Talmud.PebbleAlternatives
open Catalog

def due (asker : Person) (alwaysFull repeated : Bool) (d : Nat) :=
  if asker=«rava» ∧ (alwaysFull=true ∨ repeated=true) then 2*d else d

theorem test (r : Bool) (d : Nat) :
    due «rava» true r d ≠ due «rava» false r d ↔ r=false ∧ d>0 := by
  cases r <;> simp [due] <;> omega

theorem aggregate (a b : Nat) :
    due «rava» false false a + due «rava» false true b = a+b+b ∧ (due «rava» false false a + due «rava» false true b=2*(a+b) ↔ a=0) := by
  simp [due]; omega

end Talmud.PebbleAlternatives

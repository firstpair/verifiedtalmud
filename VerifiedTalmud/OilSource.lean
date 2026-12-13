import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 91b:7-11. Rabbi sets three log. Rav Huna son of Rav Natan cites a meal-offering source with precisely that amount against Rav Pappa’s restriction.
MODEL: Model the numerical contrast with the one-log minimum and the counterexample to an exclusive source inference.
-/
namespace Talmud.OilSource
open Catalog

def enough (v : Person) (logs : Nat) := (if v=«rabi» then 3 else 1)≤logs
def witness (v : Person) (meal : Prop) (logs : Nat) := v=«rav-huna-b-rav-natan» ∧ meal ∧ logs=3

theorem range (n : Nat) :
    (1≤n ∧ ¬enough «rabi» n) ↔ n=1 ∨ n=2 := by
  simp [enough]; omega

theorem refute (m n : Prop) (x : Nat) (h : witness «rav-huna-b-rav-natan» m x) (k : n ↔ ¬m) :
    enough «rabi» x ∧ ¬n := by
  simp [enough,witness,«rabi»,«rav-huna-b-rav-natan»] at * <;> grind

end Talmud.OilSource

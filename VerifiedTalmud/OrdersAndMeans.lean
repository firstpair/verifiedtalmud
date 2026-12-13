import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 114b:2-3. Rabba bar Avuh argues from difficulty mastering four orders to difficulty mastering six.
MODEL: Use a common nonnegative study capacity and weakly increasing demands. The argument concerns resource limits, not intellectual worth.
-/
namespace Talmud.OrdersAndMeans
open Catalog

def test (v : Person) (budget demand : Nat) := v=«rabbah-b-avuha» ∧ demand≤budget

theorem extension (b f s : Nat) (h : ¬test «rabbah-b-avuha» b f) (k : f≤s) :
    ¬test «rabbah-b-avuha» b s := by
  simp [test] at * <;> omega

theorem reverse (b f s : Nat) :
    (test «rabbah-b-avuha» b f ∧ ¬test «rabbah-b-avuha» b s) ↔ f≤b ∧ b<s := by
  simp [test] at * <;> omega

end Talmud.OrdersAndMeans

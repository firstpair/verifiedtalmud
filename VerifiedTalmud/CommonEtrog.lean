import VerifiedTalmud.Catalog
/-! 137b:3–4. Count etrogim available for distinct assignments, including the brother taking the fruit. Treat substitutes separately. -/
namespace Talmud.CommonEtrog
open Catalog

def fulfills (p : Person) (eat : Bool) (others fruits : Nat) :=
  p = «rabbah-b-rav-huna» ∧ eat = true ∧ others+1 ≤ fruits
theorem shortage (k n : Nat) (h : n ≤ k) : ¬ fulfills «rabbah-b-rav-huna» true k n := by simp [fulfills]; omega
theorem reserve (k n : Nat) : fulfills «rabbah-b-rav-huna» true k n ↔ n > 0 ∧ k ≤ n-1 := by simp [fulfills]; omega
theorem extraBrother (b : Bool) (k n : Nat) : fulfills «rabbah-b-rav-huna» b (k+1) (n+1) ↔ fulfills «rabbah-b-rav-huna» b k n := by
  simp [fulfills]

end Talmud.CommonEtrog

import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 87a:4-8. Rabban Gamliel’s ten gold pieces prompt the distinction between pricing one mitzva and pricing each blessing. Grace supplies four blessings.
MODEL: Scale the compensatory hypotheses uniformly without deciding other valuations.
-/
namespace Talmud.BlessingValuation
open Catalog

def test (v : Person) (perBlessing : Bool) (count : Nat) := if v=«rabban-gamliel» ∧ perBlessing then 10*count else 10

theorem agreement (n : Nat) :
    test «rabban-gamliel» true n=test «rabban-gamliel» false n ↔ n=1 := by
  simp [test] at * <;> omega

theorem grace (n : Nat) :
    test «rabban-gamliel» true n=40 ↔ n=4 := by
  simp [test] at * <;> omega

end Talmud.BlessingValuation

import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 56a:6-8. The objection brought by Rav Ashi distinguishes excluding intervening days from cancelling prior credit.
MODEL: Compare an excluded interruption preserving earlier days with cancellation, leaving the remaining term truncated at zero.
-/
namespace Talmud.TallyInterruption
open Catalog

def test (v : Person) (term prior afterDays : Nat) := if v=«rav-ashi» then term-(prior+afterDays) else term-afterDays

theorem difference (n p a : Nat) :
    n-a-test «rav-ashi» n p a=min p (n-a) := by
  simp [test] at * <;> omega

theorem finish (n p a : Nat) :
    test «rav-ashi» n p a=0 ∧ n-a>0 ↔ a<n ∧ n≤p+a := by
  simp [test] at * <;> omega

end Talmud.TallyInterruption

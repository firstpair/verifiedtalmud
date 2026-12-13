import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 17a:9-10. Rava asks about a waiting period. An express warning before undertaking the vow removes the proposed need.
MODEL: Compare immediate and delayed tests on elapsed time alone with a symbolic positive waiting period. Leave the dilemma open.
-/
namespace Talmud.WarningDelay
open Catalog

def test (v : Person) (warned : Prop) (period elapsed : Nat) := v=«rava» ∧ (warned ∨ period≤elapsed)

theorem gap (p t : Nat) :
    (test «rava» True p t ∧ ¬test «rava» False p t) ↔ t<p := by
  simp [test] at * <;> grind

theorem offset (p t n : Nat) :
    test «rava» False p (t+n) ↔ p-t≤n := by
  simp [test] at * <;> omega

end Talmud.WarningDelay

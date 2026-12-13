import VerifiedTalmud.Catalog

namespace Talmud.DepositFormula
open Catalog
set_option autoImplicit false

/- The denials address the five claimants separately throughout.
   Bits record whether the oath word was repeated after each address. -/
def enough (p : Person) (a b c d e : Prop) :=
  if p = «rabbi-eliezer-b-hyrcanus» then e else a ∧ b ∧ c ∧ d ∧ e

theorem gap (a b c d e : Prop) :
    enough «rabbi-eliezer-b-hyrcanus» a b c d e ∧
    ¬enough «shimon-bar-yochai» a b c d e ↔ e ∧ ¬(a ∧ b ∧ c ∧ d) := by
  simp [enough,show «shimon-bar-yochai» ≠ «rabbi-eliezer-b-hyrcanus» by decide]
  grind

theorem no_last_only (test : Prop → Prop) :
    ¬∀ a b c d e, enough «shimon-bar-yochai» a b c d e ↔ test e := by
  intro f
  have x := f True True True True True
  have y := f False True True True True
  simp [enough,show «shimon-bar-yochai» ≠ «rabbi-eliezer-b-hyrcanus» by decide] at x y
  exact y x

end Talmud.DepositFormula

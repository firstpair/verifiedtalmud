import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 18b:16. Rabbi Tarfon divides the disputed survivor while Rabbi Akiva puts proof on the claimant.
MODEL: Take the no-proof case with the owner in possession and value measured in divisible units. Record the priest’s award.
-/
namespace Talmud.SurvivingShareRecovery
open Catalog

def test (v : Person) (n x : Nat) := (v=«rabbi-tarfon» ∧ n=x+x) ∨ (v=«rabbi-akiva» ∧ x=0)

theorem criterion (n x : Nat) (h : test «rabbi-tarfon» n x) :
    (test «rabbi-akiva» n x ↔ n=0) ∧ (0<n → x<n) := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

theorem boundary (m n x y : Nat) (h : test «rabbi-tarfon» m x) (q : test «rabbi-tarfon» n y) :
    test «rabbi-tarfon» (m+n) (x+y) ∧ (test «rabbi-akiva» (m+n) (x+y) ↔ m=0 ∧ n=0) := by
  simp [test,«rabbi-tarfon»,«rabbi-akiva»] at * <;> grind

end Talmud.SurvivingShareRecovery

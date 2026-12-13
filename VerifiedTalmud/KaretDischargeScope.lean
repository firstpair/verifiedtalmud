import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 23a:19. Rabbi Hananiah ben Gamliel describes the removal of a prior liability.
MODEL: Model his implication as a constraint on continued liability. Require that continuation presupposes initial liability, without assuming a converse to the discharge rule.
-/
namespace Talmud.KaretDischargeScope
open Catalog

def test (v : Person) (i d r : Prop) := v=«rabbi-hananiah-b-gamaliel» ∧ ((r → i) ∧ (i ∧ d → ¬r))

theorem criterion (i d : Prop) :
    test «rabbi-hananiah-b-gamaliel» i d True ∧ test «rabbi-hananiah-b-gamaliel» i d False ↔ i ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (i r : Prop) :
    test «rabbi-hananiah-b-gamaliel» i False r ∧ ¬test «rabbi-hananiah-b-gamaliel» i True r ↔ i ∧ r := by
  simp [test] at * <;> grind

end Talmud.KaretDischargeScope

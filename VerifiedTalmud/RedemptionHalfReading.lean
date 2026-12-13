import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 11a:10-11. Rabbi Akiva and Rabbi Yishmael read the paired redemption expressions differently.
MODEL: Fix the common betrothal condition. Measure freed shares against a positive total, distinguishing exactly half from no redemption.
-/
namespace Talmud.RedemptionHalfReading
open Catalog

def test (v : Person) (t x : Nat) := 0<t ∧ (v=«rabbi-akiva» ∧ t=2*x ∨ v=«rabbi-yishmael-b-elisha» ∧ x=0)

theorem criterion (t x : Nat) (h : test «rabbi-akiva» t x) :
    0<x ∧ t-x=x ∧ ¬test «rabbi-yishmael-b-elisha» t x := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at * <;> grind

theorem boundary (t x : Nat) (h : test «rabbi-yishmael-b-elisha» t x) :
    test «rabbi-akiva» (2*t) (t+x) ∧ ¬test «rabbi-akiva» t x := by
  simp [test,«rabbi-akiva»,«rabbi-yishmael-b-elisha»] at * <;> grind

end Talmud.RedemptionHalfReading

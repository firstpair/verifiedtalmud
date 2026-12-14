import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 5a:14-17. Rava’s distinction extends to fines and turns on preexisting judgment at testimony.
MODEL: Model when a fine was already judicially fixed, distinguishing an earlier event from its verdict. Use strict prior instants and leave ties outside the application.
-/
namespace Talmud.VerdictTimeIntervention
open Catalog

def test (v : Person) (e j t : Nat) := v=«rava» ∧ (e≤j ∧ j<t)

theorem criterion (e j t : Nat) (q : e≤j) :
    e<t ∧ ¬test «rava» e j t ↔ e<t ∧ t≤j := by
  simp [test] at * <;> grind

theorem boundary (e j t k : Nat) (q : test «rava» e j t) :
    ¬test «rava» e (j+k) t ↔ t-j≤k := by
  simp [test] at * <;> grind

end Talmud.VerdictTimeIntervention

import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 46b:12-13. Abaye bars the doubtful eighth but permits the doubtful ninth.
MODEL: Test exclusion of any possible seventh day with a fixed one-day uncertainty and then vary the earliest possible day as a sensitivity check.
-/
namespace Talmud.EtrogDoubtBoundary
open Catalog

def test (v : Person) (d e : Nat) := v=«abaye» ∧ (e≤d ∧ 7<e)

theorem criterion (d : Nat) (h : d=8 ∨ d=9) :
    test «abaye» d (d-1) ↔ d=9 := by
  simp [test] at * <;> grind

theorem boundary (d e u : Nat) (q : test «abaye» d e) :
    test «abaye» d (e-u) ↔ u<e-7 := by
  simp [test] at * <;> grind

end Talmud.EtrogDoubtBoundary

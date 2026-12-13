import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 18a:12. Rabbah bar Avuh identifies the individual’s opportunity with the ten days from New Year to Atonement.
MODEL: Count the opening day as one. Use a discrete span with both named days included.
-/
namespace Talmud.TenDayApproach
open Catalog

def test (v : Person) (start day : Nat) := v=«rabbah-b-avuha» ∧ start≤day ∧ day<start+10

theorem criterion (s d : Nat) :
    test «rabbah-b-avuha» s d ∧ test «rabbah-b-avuha» s (d+9) ↔ d=s := by
  simp [test] at * <;> grind

theorem boundary (s d n : Nat) (_h : test «rabbah-b-avuha» s d) :
    test «rabbah-b-avuha» s (d+n) ↔ d-s+n≤9 := by
  simp [test] at * <;> grind

end Talmud.TenDayApproach

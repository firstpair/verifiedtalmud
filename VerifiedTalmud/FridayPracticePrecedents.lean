import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 27a:13-14. Rav’s early Friday prayer and Rav Huna’s wait until evening supply competing precedents.
MODEL: On a discrete timeline consider just the disputed interval beginning at a with evening at b. Compare a schedule allowing commencement at a with a later start b, without assigning an exact clock time to either practice.
-/
namespace Talmud.FridayPracticePrecedents
open Catalog

def test (v : Person) (a b t : Nat) := a<b ∧ ((v=«rav» ∧ a≤t) ∨ (v=«rav-huna» ∧ b≤t))

theorem criterion (a b t : Nat) :
    test «rav» a b t ∧ ¬test «rav-huna» a b t ↔ a≤t ∧ t<b := by
  simp [test,«rav»,«rav-huna»] at * <;> grind

theorem boundary (a b t k : Nat) (h : test «rav» a b t) :
    test «rav-huna» a b (t+k) ↔ b-t≤k := by
  simp [test,«rav»,«rav-huna»] at * <;> grind

end Talmud.FridayPracticePrecedents

import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 24b:18. One baraita permits covered recitation while passing through the alley. The other requires even ongoing recitation to stop.
MODEL: Assume the stated covering for Huna’s reading. Compare uninterrupted passages of recitation against the alley interval.
-/
namespace Talmud.AlleyRecitationPause
open Catalog

def test (v : Person) (enter leave start stop : Nat) := v=«rav-huna» ∨ v=«rav-chisda» ∧ (stop≤enter ∨ leave≤start)

theorem criterion (e l s d : Nat) (_h : e<l) (_k : s<d) :
    test «rav-huna» e l s d ∧ ¬test «rav-chisda» e l s d ↔ s<l ∧ e<d := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

theorem boundary (e l s d k : Nat) (_h : e≤s) (_k : s<d) :
    test «rav-chisda» e l (s+k) (d+k) ↔ l-s≤k := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

end Talmud.AlleyRecitationPause

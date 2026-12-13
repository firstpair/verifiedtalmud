import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 69b:6-8. Rav Aha son of Rav Yosef proposes to Rav Ashi that the number counted was unknown, then the objection removes an immersion.
MODEL: In the proposed fifteen-slot explanation, fourteen are held fixed and the disputed slot depends on zero counted days being possible. Rav Ashi is the addressee. A lower bound of zero is taken to allow zero.
-/
namespace Talmud.CountingZeroPossibility
open Catalog

def test (v : Person) (d n : Nat) := v=«rav-ashi» ∧ ((d=0 ∧ n=15 ∨ 0<d ∧ n=14))

theorem criterion (d n : Nat) (q : test «rav-ashi» d n) :
    test «rav-ashi» (d+1) (n-1) ↔ d=0 := by
  simp [test] at * <;> grind

theorem boundary (d e n : Nat) (q : test «rav-ashi» d n) (k : test «rav-ashi» e n) :
    d=0 ↔ e=0 := by
  simp [test] at * <;> grind

end Talmud.CountingZeroPossibility

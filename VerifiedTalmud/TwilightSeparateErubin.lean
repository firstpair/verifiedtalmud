import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 76a:4-5. Rava permits two independent eruv cases whose twilight assumptions cannot both describe one definite instant.
MODEL: Let d mean twilight treated as day. The first eruv needs twilight consumption after the boundary, the second needs twilight placement before it.
-/
namespace Talmud.TwilightSeparateErubin
open Catalog

def test (v : Person) (a d : Prop) := v=«rava» ∧ ((a ↔ ¬d))

theorem criterion (a : Prop) :
    test «rava» a (¬a) ∧ test «rava» (¬a) a := by
  simp [test] at * <;> grind

theorem boundary (a d : Prop) (h : test «rava» a d) :
    ¬test «rava» (¬a) d ∧ (test «rava» (¬a) (¬d)) := by
  simp [test] at * <;> grind

end Talmud.TwilightSeparateErubin

import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 10:2:5. Rabbi Haggai raises the instruction objection, answered with a five-year cutoff.
MODEL: Use completed years, prohibition through year five and permission thereafter, as a hypothetical partial instruction. This is an error case, not a practical rule.
-/
namespace Talmud.PartialCourtInstruction
open Catalog

def test (v : Person) (t : Nat) := v=«rabbi-haggai» ∧ (5<t)

theorem criterion (t u : Nat) (q : t≤u) :
    (test «rabbi-haggai» t ↔ test «rabbi-haggai» u) ↔ u≤5 ∨ 5<t := by
  simp [test] at * <;> grind

theorem boundary (t : Nat) :
    ¬test «rabbi-haggai» t ∧ test «rabbi-haggai» (t+1) ↔ t=5 := by
  simp [test] at * <;> grind

end Talmud.PartialCourtInstruction

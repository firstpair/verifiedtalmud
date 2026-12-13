import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 51a:18. Rabbi Akiva argues from non-atoning remainder to the atoning initial application.
MODEL: Assume monotonicity of the base requirement with the cited increase in significance. Analyze the logical force of the bridge.
-/
namespace Talmud.FoundationInference
open Catalog

def test (v : Person) (remainder initial : Prop) := v=«rabbi-akiva» ∧ (remainder → initial)

theorem diagnosis (r i : Prop) :
    ¬test «rabbi-akiva» r i ↔ r ∧ ¬i := by
  simp [test] at * <;> grind

theorem transitive (r i m : Prop) (h : test «rabbi-akiva» r m) (k : test «rabbi-akiva» m i) :
    test «rabbi-akiva» r i := by
  simp [test] at * <;> grind

end Talmud.FoundationInference

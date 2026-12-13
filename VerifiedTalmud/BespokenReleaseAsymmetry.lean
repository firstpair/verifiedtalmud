import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 2:2:4. Rabbi Shimon’s asymmetric release requirement follows by considering both possible effects of the declaration.
MODEL: A sufficient release either addresses the established widow or relies on the declaration having acquired. Test sufficiency across both possibilities.
-/
namespace Talmud.BespokenReleaseAsymmetry
open Catalog

def test (v : Person) (b d : Prop) := v=«shimon-bar-yochai» ∧ ((¬b ∨ d))

theorem criterion (b : Prop) :
    test «shimon-bar-yochai» b True ∧ test «shimon-bar-yochai» b False ↔ ¬b := by
  simp [test] at * <;> grind

theorem boundary (b d : Prop) (q : ¬test «shimon-bar-yochai» b d) :
    test «shimon-bar-yochai» (¬b) d ∧ test «shimon-bar-yochai» b (¬d) ∧ b := by
  simp [test] at * <;> grind

end Talmud.BespokenReleaseAsymmetry

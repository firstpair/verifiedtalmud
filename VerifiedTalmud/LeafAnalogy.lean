import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 20a:9. Rav Ashi adduces the olive leaf. The reply notes its capacity to be combined with other leaves.
MODEL: Model necessary-value theories consistent with the accepted leaf, distinguishing intrinsic and aggregate utility.
-/
namespace Talmud.LeafAnalogy
open Catalog

def test (v : Person) (strict individual aggregate : Prop) := v=«rav-ashi» ∧ (strict → individual ∨ aggregate)

theorem separation (i a : Prop) :
    (test «rav-ashi» True i a ∧ ¬i) ↔ ¬i ∧ a := by
  simp [test] at * <;> grind

theorem counterexample (s i a : Prop) (h : test «rav-ashi» s i a) :
    ¬test «rav-ashi» s False False ↔ s ∧ (i ∨ a) := by
  simp [test] at * <;> grind

end Talmud.LeafAnalogy

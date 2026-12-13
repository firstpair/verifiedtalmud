import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 4:3:3. The answer distinguishes an ordinary wife’s burial from the case made dependent on the settlement.
MODEL: Follow the negative Hebrew אף על פי שאין לה כתובה. Model entitlement in two contexts without generalizing who must pay.
-/
namespace Talmud.BurialSupportDistinction
open Catalog

def test (a k : Prop) := a ∨ k

theorem criterion (a k : Prop) :
    test a k ∧ ¬test False k ↔ a ∧ ¬k := by
  simp [test] at * <;> grind

theorem boundary (a b k : Prop) :
    test a k ∧ test b k ↔ test (a ∧ b) k := by
  simp [test] at * <;> grind

end Talmud.BurialSupportDistinction

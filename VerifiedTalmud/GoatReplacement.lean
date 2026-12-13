import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 28a:7-8. Rabbi Shimon accepts a replacement without new lots and retains the surviving goat.
MODEL: Model two possible obstacles as necessary conditions for valid reuse. Sufficiency is not assumed.
-/
namespace Talmud.GoatReplacement
open Catalog

def test (v : Person) (reuse permanent lots redrawn : Prop) :=
  v=«shimon-bar-yochai» ∧ (reuse → ¬permanent ∧ (lots → redrawn))

theorem deduction (p l : Prop) :
    test «shimon-bar-yochai» True p l False ↔ ¬p ∧ ¬l := by
  simp [test] at * <;> grind

theorem underdetermined (p : Prop) :
    (∀ l : Prop, test «shimon-bar-yochai» True p l True) ↔ ¬p := by
  simp [test] at * <;> grind

end Talmud.GoatReplacement

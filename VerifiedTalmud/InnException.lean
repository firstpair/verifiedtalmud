import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 80b:4. Rabbi Shimon allows the one-man two-women case with his wife present.
MODEL: Limit to the two stated arrangements, using a separate flag for the wife as the accompanying safeguard.
-/
namespace Talmud.InnException
open Catalog

def test (v : Person) (twoMen wife : Prop) := twoMen ∨ (v=«shimon-bar-yochai» ∧ wife)

theorem exceptional (m w : Prop) :
    test «shimon-bar-yochai» m w ∧ ¬m ↔ ¬m ∧ w := by
  simp [test] at * <;> grind

theorem stable (m : Prop) :
    (∀ w, test «shimon-bar-yochai» m w) ↔ m := by
  constructor
  · intro h; simpa [test] using h False
  · intro h w; exact Or.inl h

end Talmud.InnException

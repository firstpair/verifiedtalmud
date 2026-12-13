import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 48b:4. Rabbi Akiva answers Rabbi Yishmael’s textual proof with the narrow case of a twilight purchase and insufficient time.
MODEL: Compare scopes for explaining the verse only.
-/
namespace Talmud.TwilightPurchaseReading
open Catalog

def test (v : Person) (t i : Prop) := v=«rabbi-yishmael-b-elisha» ∨ v=«rabbi-akiva» ∧ t ∧ i

theorem criterion (t i : Prop) :
    test «rabbi-yishmael-b-elisha» t i ∧ ¬test «rabbi-akiva» t i ↔ ¬t ∨ ¬i := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (t i : Prop) :
    test «rabbi-yishmael-b-elisha» t i ∧ test «rabbi-akiva» t i ↔ t ∧ i := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.TwilightPurchaseReading

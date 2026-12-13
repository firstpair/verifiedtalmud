import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 64b:12-14. Rabbi Elazar son of Rabbi Shimon broadens one personal category while narrowing the worship category.
MODEL: Abstract the listed self or child cases by two separate axes. The first flag selects Rabbi Elazar’s account over the anonymous alternative. The others identify the self case and the specified form of worship. Compare only these classes with other conditions fixed. No procedural content.
-/
namespace Talmud.PersonalScopeInversion
open Catalog

def test (v : Person) (b s m : Prop) := v=«rabbi-elazar-b-shimon» ∧ ((b ∧ m ∨ ¬b ∧ ¬s))

theorem criterion (s m : Prop) :
    test «rabbi-elazar-b-shimon» True s m ∧ ¬test «rabbi-elazar-b-shimon» False s m ↔ s ∧ m := by
  simp [test] at * <;> grind

theorem boundary (s m : Prop) :
    ¬test «rabbi-elazar-b-shimon» True s m ∧ test «rabbi-elazar-b-shimon» False s m ↔ ¬s ∧ ¬m := by
  simp [test] at * <;> grind

end Talmud.PersonalScopeInversion

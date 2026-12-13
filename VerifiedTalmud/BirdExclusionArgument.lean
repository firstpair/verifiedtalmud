import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 5:12:5. Yoḥanan transmits Yishmael’s exclusion of a living creature in resolving which bird is prohibited.
MODEL: Compare the two possible assignments assuming precisely one bird is subject to the benefit prohibition. No generalization outside the pair.
-/
namespace Talmud.BirdExclusionArgument
open Catalog

def test (v : Person) (enforce live dead : Prop) := v=«rabbi-yishmael-b-elisha» ∧ ¬(live ↔ dead) ∧ (enforce → ¬live)

theorem criterion (l d : Prop) :
    test «rabbi-yishmael-b-elisha» True l d ↔ ¬l ∧ d := by
  simp [test] at * <;> grind

theorem boundary (l d : Prop) :
    test «rabbi-yishmael-b-elisha» False l d ∧ ¬test «rabbi-yishmael-b-elisha» True l d ↔ l ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.BirdExclusionArgument

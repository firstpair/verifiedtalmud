import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 48a:8-10. The objection contrasts Rabbi Yose bar Yehuda’s prohibition of the trunk with the suggested universal ban on new growth.
MODEL: Test whether the proposed interpretation can fit a requirement that trimming make a difference and that the trunk remain free. The flag r selects Rabbi Yose’s proposed branch. The other assumes growth forbidden even without trimming.
-/
namespace Talmud.TrimmedTreeDilemma
open Catalog

def test (v : Person) (r t g : Prop) := v=«rabbi-yose-b-yehudah» ∧ ((r → ¬t) ∧ (¬r → ¬g))

theorem criterion (r : Prop) :
    ¬test «rabbi-yose-b-yehudah» r True True := by
  simp [test] at * <;> grind

theorem boundary (t g : Prop) :
    test «rabbi-yose-b-yehudah» True t g ∧ ¬test «rabbi-yose-b-yehudah» False t g ↔ ¬t ∧ g := by
  simp [test] at * <;> grind

end Talmud.TrimmedTreeDilemma

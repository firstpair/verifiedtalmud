import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 109a:4-7. Rabbi Shimon denies formation of the qualified vow while the alternative account distinguishes responsibility.
MODEL: For an offering commitment compare liability after performance outside the Temple with the existence of the original obligation. A switch selects Rabbi Shimon’s view over the limitation of responsibility.
-/
namespace Talmud.OniasUndertakingScope
open Catalog

def test (v : Person) (q s o r : Prop) := v=«shimon-bar-yochai» ∧ ((o ↔ ¬s ∨ ¬q) ∧ (r ↔ o ∧ ¬q))

theorem criterion (q o r : Prop) :
    test «shimon-bar-yochai» q True o r ∧ test «shimon-bar-yochai» q False o r ↔ ¬q ∧ o ∧ r := by
  simp [test] at * <;> grind

theorem boundary (q s o r : Prop) (h : test «shimon-bar-yochai» q s o r) :
    (o ∧ ¬r ↔ q ∧ ¬s) ∧ (¬o → ¬r) := by
  simp [test] at * <;> grind

end Talmud.OniasUndertakingScope

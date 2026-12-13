import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 21a:8-9. Rabbi Eliezer’s position is explained by a broader classification rather than rejecting the verbal analogy.
MODEL: Track the analogy requirement, accepted classification and other conditions. Test inferential alternatives only.
-/
namespace Talmud.DefinitionOrAnalogy
open Catalog

def test (v : Person) (a s c : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ (c ∧ (a → s))

theorem criterion (s c : Prop) :
    test «rabbi-eliezer-b-hyrcanus» False s c ∧ ¬test «rabbi-eliezer-b-hyrcanus» True s c ↔ c ∧ ¬s := by
  simp [test] at * <;> grind

theorem boundary (a s c : Prop) (q : test «rabbi-eliezer-b-hyrcanus» a s c) (h : a) :
    test «rabbi-eliezer-b-hyrcanus» False s c ∧ ¬test «rabbi-eliezer-b-hyrcanus» True (¬s) c := by
  simp [test] at * <;> grind

end Talmud.DefinitionOrAnalogy

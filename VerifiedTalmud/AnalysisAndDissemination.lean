import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 85b:4. Resh Lakish’s comparison with Ḥiyya is accepted for analysis but rejected for dissemination.
MODEL: Test whether matching a model of scholarship in one dimension suffices to match both. Do not infer numerical merit.
-/
namespace Talmud.AnalysisAndDissemination
open Catalog

def test (v : Person) (teacher : Person) (includeTeaching analysis spread : Prop) := v=«rabbi-shimon-b-lakish» ∧ teacher=«rabbi-chiyya» ∧ analysis ∧ (includeTeaching → spread)

theorem criterion (a s : Prop) :
    test «rabbi-shimon-b-lakish» «rabbi-chiyya» False a s ∧ ¬test «rabbi-shimon-b-lakish» «rabbi-chiyya» True a s ↔ a ∧ ¬s := by
  simp [test,«rabbi-shimon-b-lakish»,«rabbi-chiyya»] at * <;> grind

theorem boundary (s : Prop) :
    (∀ a, test «rabbi-shimon-b-lakish» «rabbi-chiyya» False a s → test «rabbi-shimon-b-lakish» «rabbi-chiyya» True a s) ↔ s := by
  constructor
  · intro h
    exact (h True (by simp [test])).2.2.2 trivial
  · intro h a
    simp [test,h]

end Talmud.AnalysisAndDissemination

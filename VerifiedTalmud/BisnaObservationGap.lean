import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 54b:11-13. Rabbi Yitzhak bar Bisna proposes the high priest’s report as evidence of credibility, but an observation through a door could account for it.
MODEL: Model explanation by trust t or independently secured contemporaneous evidence. Hearing h needs secure timing s while observation o supplies it directly.
-/
namespace Talmud.BisnaObservationGap
open Catalog

def test (v : Person) (t h s o : Prop) := v=«rav-yitzhak-b-bisna» ∧ (t ∨ (h ∧ s) ∨ o)

theorem criterion (h s o : Prop) :
    test «rav-yitzhak-b-bisna» True h s o ∧ ¬test «rav-yitzhak-b-bisna» False h s o ↔ ¬o ∧ (¬h ∨ ¬s) := by
  simp [test] at * <;> grind

theorem boundary (h s : Prop) :
    test «rav-yitzhak-b-bisna» False h s True ∧ ¬test «rav-yitzhak-b-bisna» False h s False ↔ ¬h ∨ ¬s := by
  simp [test] at * <;> grind

end Talmud.BisnaObservationGap

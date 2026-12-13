import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 14a:12-15. Rav and Shmuel agree on responsibility for the debt even when the agent acquires it. They differ on the inference to recall.
MODEL: Model the Gemara’s second explanation, where nonacquisition independently permits retraction.
-/
namespace Talmud.RiskAndRecall
open Catalog

def test (v : Person) (acquired risk : Prop) := ¬acquired ∨ (v=«shmuel-(amora)» ∧ risk)

theorem difference (a r : Prop) :
    test «shmuel-(amora)» a r ∧ ¬test «rav» a r ↔ a ∧ r := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem deduce (a r : Prop) :
    ¬test «rav» a r ∧ ¬test «shmuel-(amora)» a r ↔ a ∧ ¬r := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.RiskAndRecall

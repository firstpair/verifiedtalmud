import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 7:2:4. Rabbi Yose son of Rabbi Abun reports Rabban Gamliel distinguishing derivatives of fire from fire itself while the Sages assimilate them.
MODEL: Compare the reported distinction with the broader criterion. Do not infer a rule for later generations from this classification.
-/
namespace Talmud.FireDerivativeClassification
open Catalog

def test (v : Person) (direct : Prop) := v=«rabban-gamliel» ∧ direct

theorem criterion (d f : Prop) :
    (d ∨ f) ∧ ¬test «rabban-gamliel» d ↔ f ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (d : Prop) :
    (∀ f : Prop, (d ∨ f) ↔ test «rabban-gamliel» d) ↔ d := by
  constructor
  · intro h
    simpa [test] using h True
  · intro h f
    simp [test,h]

end Talmud.FireDerivativeClassification

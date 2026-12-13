import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 11:5:9. Rabbi Ammi treats the oil as negligible while Rabbi Ila’s refusal is explained by independent objections.
MODEL: Model the inference from insignificance alone against the additional concerns about ownership and waste. Do not infer disagreement about the amount from differing conduct.
-/
namespace Talmud.WickIndependentObjection
open Catalog

def test (v : Person) (i g t : Prop) := (v=«rabbi-ammi» ∧ i) ∨ (v=«rabbi-ila-jerusalem» ∧ i ∧ ¬g ∧ ¬t)

theorem criterion (i g t : Prop) :
    (test «rabbi-ammi» i g t ∧ ¬test «rabbi-ila-jerusalem» i g t) ↔ i ∧ (g ∨ t) := by
  simp [test,«rabbi-ammi»,«rabbi-ila-jerusalem»] at * <;> grind

theorem boundary (i g t : Prop) (q : test «rabbi-ammi» i g t) :
    (¬test «rabbi-ila-jerusalem» i False t ∧ ¬test «rabbi-ila-jerusalem» i g False) ↔ g ∧ t := by
  simp [test,«rabbi-ammi»,«rabbi-ila-jerusalem»] at * <;> grind

end Talmud.WickIndependentObjection

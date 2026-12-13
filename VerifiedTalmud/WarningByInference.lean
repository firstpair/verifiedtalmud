import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 106b:14-17. Rava tests an unrestricted inference of a warning against positive commandments. Rav Ashi reports the distinction of possible remedy.
MODEL: Compare the objection with a qualified inference excluding remediable cases, without accepting derivation of a warning by analogy.
-/
namespace Talmud.WarningByInference
open Catalog

def test (v : Person) (punished warned _remedy : Prop) := v=«rava» ∧ punished ∧ ¬warned

theorem criterion (p w r : Prop) :
    test «rava» p w r ∧ (p ∧ ¬r → w) ↔ p ∧ ¬w ∧ r := by
  simp [test] at * <;> grind

theorem boundary (p w r : Prop) (h : test «rava» p w r) :
    ¬(p → w) ∧ ((p ∧ ¬r → w) ↔ r) := by
  simp [test] at * <;> grind

end Talmud.WarningByInference

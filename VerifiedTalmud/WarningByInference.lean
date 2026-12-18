import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 106b:14-17. Rava tests an unrestricted inference of a warning against positive commandments. Rav Ashi reports the distinction of possible remedy.
MODEL: Compare the objection with a qualified inference excluding remediable cases, without accepting derivation of a warning by analogy.
-/
namespace Talmud.WarningByInference
open Catalog

def test (v : Person) (punished warned _remedy : Prop) := v=«rava» ∧ punished ∧ ¬warned

def discussion : Person × Person := («rav-ashi»,«rav-kahana-unspecified-bavli»)

theorem criterion (p w r : Prop) : (discussion = («rav-ashi»,«rav-kahana-unspecified-bavli»)) ∧
    (test «rava» p w r ∧ (p ∧ ¬r → w) ↔ p ∧ ¬w ∧ r) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (p w r : Prop) (h : test «rava» p w r) : (discussion = («rav-ashi»,«rav-kahana-unspecified-bavli»)) ∧
    (¬(p → w) ∧ ((p ∧ ¬r → w) ↔ r)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.WarningByInference

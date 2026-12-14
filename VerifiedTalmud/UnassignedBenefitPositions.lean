import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 67a:11. Rav and Shmuel take opposing positions on permitted benefit without assignment of either answer.
MODEL: Record the two possible attributions only. Flags mean permission by Rav and by Shmuel respectively. A proposed practical choice can agree with exactly one.
-/
namespace Talmud.UnassignedBenefitPositions
open Catalog

def test (v w : Person) (r s : Prop) := v=«rav» ∧ w=«shmuel-(amora)» ∧ (¬(r ↔ s))

theorem criterion (r s p : Prop) (h : test «rav» «shmuel-(amora)» r s) :
    (p ↔ r) ↔ ¬(p ↔ s) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (r s a b : Prop) (h : test «rav» «shmuel-(amora)» r s) (k : test «rav» «shmuel-(amora)» a b) :
    (r ↔ a) ↔ (s ↔ b) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.UnassignedBenefitPositions

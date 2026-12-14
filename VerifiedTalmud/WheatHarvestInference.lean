import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 12b:10. Shmuel’s objection to Rav’s harvest is explained by the wheat’s lack of exposure to loss.
MODEL: Compare a prohibition even when loss threatens with one covering just nonperishable cases. The flag selects the wider rule and the model holds other grounds absent.
-/
namespace Talmud.WheatHarvestInference
open Catalog

def test (v : Person) (p l : Prop) := v=«shmuel-(amora)» ∧ (p ∨ ¬l)

theorem criterion (p l : Prop) (h : test «shmuel-(amora)» p l) :
    test «shmuel-(amora)» (¬p) l ↔ ¬l := by
  simp [test] at * <;> grind

theorem boundary (p l : Prop) (h : test «shmuel-(amora)» p l) :
    test «shmuel-(amora)» p (¬l) ↔ p := by
  simp [test] at * <;> grind

end Talmud.WheatHarvestInference

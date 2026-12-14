import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 121b:13-14. The validity test depends on which party completed the act.
MODEL: Use the two stated orders involving an Israelite and another party. Model only the reported valid case and leave an initial disqualifying defect outside that route.
-/
namespace Talmud.CompletionOrderAsymmetry
open Catalog

def test (i j d : Prop) := ¬i ∧ j ∧ ¬d

theorem criterion (i j d : Prop) :
    test i j d ∨ test j i d ↔ ¬(i ↔ j) ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (i j d : Prop) (p : test i j d) :
    ¬test j i d ∧ ¬test i j (¬d) := by
  simp [test] at * <;> grind

end Talmud.CompletionOrderAsymmetry

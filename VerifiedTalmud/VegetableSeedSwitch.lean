import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 2:5:8. Changing from vegetables to seed requires withholding three morbiot on the earlier maturity branch.
MODEL: Treat the later one-third milestone as the stated exception and consider only a genuine change of intent.
-/
namespace Talmud.VegetableSeedSwitch
open Catalog

def test (early : Prop) (n : Nat) := early → 3≤n

theorem criterion (n : Nat) :
    test False n ∧ ¬test True n ↔ n≤2 := by
  simp [test] at * <;> grind

theorem boundary (m n : Nat) (_q : ¬test True n) :
    test True (n+m) ↔ 3-n≤m := by
  simp [test] at * <;> grind

end Talmud.VegetableSeedSwitch

import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 10a:6. Rav Nahman bar Yitzhak challenges the lengthwise-only reading by citing Rabbi Meir’s three meshes.
MODEL: Use the translation’s minimum of three rows in each direction. Count complete paired rows conservatively by the smaller count, without deriving a weaving procedure.
-/
namespace Talmud.ThreeMeshRequirement
open Catalog

def test (v x : Person) (l w : Nat) := v=«rav-nahman-b-yitzhak» ∧ x=«rabbi-meir» ∧ (3≤min l w)

theorem criterion (l w : Nat) :
    3≤l ∧ ¬test «rav-nahman-b-yitzhak» «rabbi-meir» l w ↔ 3≤l ∧ w<3 := by
  simp [test,«rav-nahman-b-yitzhak»,«rabbi-meir»] at * <;> grind

theorem boundary (l w k : Nat) (h : 3≤l) :
    test «rav-nahman-b-yitzhak» «rabbi-meir» l (w+k) ↔ 3-w≤k := by
  simp [test,«rav-nahman-b-yitzhak»,«rabbi-meir»] at * <;> grind

end Talmud.ThreeMeshRequirement

import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 35b:9-12. Rav Nahman invokes Rabbi Meir’s obligations to argue for owner testimony.
MODEL: Treat operative priestly gifts as presupposing an admissible route. Separate the Israelite owner from other possible witnesses. This conditional reconstructs the revised argument.
-/
namespace Talmud.DoubtfulFirstbornTestimony
open Catalog

def test (v z : Person) (g o w : Prop) := v=«rav-nachman-b-yaakov» ∧ z=«rabbi-meir» ∧ ((g → o ∨ w))

theorem criterion (g o w : Prop) (h : test «rav-nachman-b-yaakov» «rabbi-meir» g o w) (p : g) (q : ¬w) :
    o ∧ ¬test «rav-nachman-b-yaakov» «rabbi-meir» g False w := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-meir»] at * <;> grind

theorem boundary (g w : Prop) :
    test «rav-nachman-b-yaakov» «rabbi-meir» g True w ∧ test «rav-nachman-b-yaakov» «rabbi-meir» g False w ↔ ¬g ∨ w := by
  simp [test,«rav-nachman-b-yaakov»,«rabbi-meir»] at * <;> grind

end Talmud.DoubtfulFirstbornTestimony

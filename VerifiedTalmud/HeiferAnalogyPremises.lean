import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sotah 9:5:5. Rabbi Jeremiah’s reported atonement analogy answers the objection that the altar has no share in the heifer.
MODEL: Distinguish an actual altar share from treating a rite as analogous by atonement. Test only the argument for extending the disqualifying defect, retaining the subsequent challenge.
-/
namespace Talmud.HeiferAnalogyPremises
open Catalog

def test (v : Person) (a c d : Prop) := v=«rabbi-yirmeyah» ∧ (((a ∨ c) → d))

theorem criterion (a c d : Prop) (q : test «rabbi-yirmeyah» a c d) (h : ¬d) :
    ¬a ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (a c d : Prop) :
    test «rabbi-yirmeyah» a False d ∧ ¬test «rabbi-yirmeyah» a c d ↔ ¬a ∧ c ∧ ¬d := by
  simp [test] at * <;> grind

end Talmud.HeiferAnalogyPremises

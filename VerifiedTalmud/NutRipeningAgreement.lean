import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maasrot 1:2:10. Rabbi Yehuda names the inner skin while the Sages explicitly agree on the other cited nuts.
MODEL: Let a identify the group with stated agreement, c the container and s the skin. Compare Rabbi Yehuda’s trigger with the Sages’ class-dependent trigger without assuming an ordering between the two signs.
-/
namespace Talmud.NutRipeningAgreement
open Catalog

def test (v : Person) (a c s : Prop) := v=«rabbi-yehudah-b-ilai» ∧ (¬(s ↔ (a ∧ s ∨ ¬a ∧ c)))

theorem criterion (a c s : Prop) :
    test «rabbi-yehudah-b-ilai» a c s ↔ ¬a ∧ ¬(c ↔ s) := by
  simp [test] at * <;> grind

theorem boundary (a c : Prop) :
    (test «rabbi-yehudah-b-ilai» a c True ∨ test «rabbi-yehudah-b-ilai» a c False) ↔ ¬a := by
  simp [test] at * <;> grind

end Talmud.NutRipeningAgreement

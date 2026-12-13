import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 59a:14-16. Rabbi Yirmeya compares the field already sold and Rav Pappa objects that the underlying subject remains in her possession.
MODEL: Track likeness to the sold field on lack of immediate authority and lack of underlying possession. These are tests of the analogy, not final rulings.
-/
namespace Talmud.ConsecrationAnalogyControl
open Catalog

def test (v : Person) (a p : Prop) := v=«rabbi-yirmeyah» ∧ ¬a ∨ v=«rav-pappa» ∧ ¬a ∧ ¬p

theorem criterion (a p : Prop) :
    test «rabbi-yirmeyah» a p ∧ ¬test «rav-pappa» a p ↔ ¬a ∧ p := by
  simp [test,«rabbi-yirmeyah»,«rav-pappa»] at * <;> grind

theorem boundary (a p : Prop) :
    (test «rav-pappa» a p ∨ test «rav-pappa» a (¬p)) ∧ ¬(test «rav-pappa» a p ∧ test «rav-pappa» a (¬p)) ↔ test «rabbi-yirmeyah» a p := by
  simp [test,«rabbi-yirmeyah»,«rav-pappa»] at * <;> grind

end Talmud.ConsecrationAnalogyControl

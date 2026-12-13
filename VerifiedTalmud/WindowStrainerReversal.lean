import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 137b:11-13. Rabbi Eliezer and the sages reverse comparative strictness between suspending the Festival strainer and closing the window.
MODEL: The first flag selects Rabbi Eliezer rather than the sages. The second selects the window case. The last two record attachment and suspension of its shutter.
-/
namespace Talmud.WindowStrainerReversal
open Catalog

def test (v : Person) (a w t h : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ((¬w ∧ a ∨ w ∧ (¬a ∨ t ∧ h)))

theorem criterion (w t h : Prop) :
    test «rabbi-eliezer-b-hyrcanus» True w t h ∧ ¬test «rabbi-eliezer-b-hyrcanus» False w t h ↔ ¬w := by
  simp [test] at * <;> grind

theorem boundary (w t h : Prop) :
    test «rabbi-eliezer-b-hyrcanus» False w t h ∧ ¬test «rabbi-eliezer-b-hyrcanus» True w t h ↔ w ∧ (¬t ∨ ¬h) := by
  simp [test] at * <;> grind

end Talmud.WindowStrainerReversal

import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Maaser Sheni 5:5:7. Rabbi Elazar’s report in Simai’s name seeks a genuinely distinguishing use for the restriction concerning the dead.
MODEL: Compare anointing with goods already impermissible for the living under the stated inference.
-/
namespace Talmud.DeadUseContrast
open Catalog

def test (v w : Person) (l d : Prop) := v=«rabbi-elazar-b-pedat» ∧ w=«rebbi-simai» ∧ (l ∧ ¬d)

theorem criterion (l d : Prop) :
    test «rabbi-elazar-b-pedat» «rebbi-simai» l d ↔ ¬(l → d) := by
  simp [test,«rabbi-elazar-b-pedat»,«rebbi-simai»] at * <;> grind

theorem boundary (l d a b : Prop) (q : test «rabbi-elazar-b-pedat» «rebbi-simai» l d) (k : ¬a) (h : b → a) :
    ¬b ∧ ¬test «rabbi-elazar-b-pedat» «rebbi-simai» a b ∧ ¬(l ↔ a) := by
  simp [test,«rabbi-elazar-b-pedat»,«rebbi-simai»] at * <;> grind

end Talmud.DeadUseContrast

import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Metzia 1:6:3. Rabbi Elazar’s return grounds are challenged, then a same-day qualification appears in Rabbi Yohanan’s name.
MODEL: Compare the reach of the stated grounds only, not a definitive judgment on collusion.
-/
namespace Talmud.DebtDocumentSafeguards
open Catalog

def test (v : Person) (a p d : Prop) := v=«rabbi-elazar-b-pedat» ∧ (a ∨ p) ∨ v=«rabbi-yochanan-b-napacha» ∧ d

theorem criterion (a p d : Prop) :
    test «rabbi-elazar-b-pedat» a p d ∧ ¬test «rabbi-yochanan-b-napacha» a p d ↔ ¬d ∧ (a ∨ p) := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (a p d : Prop) (_h : test «rabbi-yochanan-b-napacha» a p d) (q : ¬test «rabbi-elazar-b-pedat» a p d) :
    ¬a ∧ ¬p ∧ test «rabbi-elazar-b-pedat» True p d := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.DebtDocumentSafeguards

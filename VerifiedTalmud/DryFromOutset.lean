import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Niddah 3:2:4. Rabbi Yose bar Hanina distinguishes blood dry at discharge from a case initially wet while Rabbi Elazar regards the dry case as impure.
MODEL: Restrict to material accepted as blood and now dry. Let w indicate earlier wetness and p the proposed ritual impurity. Do not extend to the separately contested identifications.
-/
namespace Talmud.DryFromOutset
open Catalog

def test (v : Person) (w p : Prop) := (v=«rabbi-elazar-b-pedat» ∧ p) ∨ (v=«rabbi-yose-b-chanina» ∧ (w ↔ p))

theorem criterion (w p : Prop) :
    (test «rabbi-elazar-b-pedat» w p ∧ test «rabbi-yose-b-chanina» w p) ↔ w ∧ p := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (w p : Prop) (h : test «rabbi-yose-b-chanina» w p) :
    test «rabbi-yose-b-chanina» (¬w) (¬p) ∧ (test «rabbi-elazar-b-pedat» w p ↔ ¬test «rabbi-elazar-b-pedat» (¬w) (¬p)) := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.DryFromOutset

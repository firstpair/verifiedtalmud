import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 49b:13. Rabbi Eleazar’s teaching about Torah of kindness has alternative readings involving motive and teaching others.
MODEL: Compare studying for its own sake and studying in order to teach as independent intentions. The flag selects a version, without conflating either with actual instruction.
-/
namespace Talmud.TorahKindnessReadings
open Catalog

def test (v : Person) (q l t : Prop) := v=«rabbi-elazar-b-pedat» ∧ ((q ∧ l ∨ ¬q ∧ t))

theorem criterion (l t : Prop) :
    (test «rabbi-elazar-b-pedat» True l t ↔ test «rabbi-elazar-b-pedat» False l t) ↔ (l ↔ t) := by
  simp [test] at * <;> grind

theorem boundary (q l t : Prop) (h : test «rabbi-elazar-b-pedat» q l t) :
    ¬test «rabbi-elazar-b-pedat» (¬q) l t ↔ ¬l ∨ ¬t := by
  simp [test] at * <;> grind

end Talmud.TorahKindnessReadings

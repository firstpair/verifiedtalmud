import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 103b:6-7. Rabbi Elazar’s distinction helps the argument for attributing the restriction to Rabbi Eliezer.
MODEL: Model a restriction as arising from shared liability in the instrument case or Rabbi Eliezer’s further decree in the other case. Hold the setting of the objection fixed.
-/
namespace Talmud.HandMethodAttribution
open Catalog

def test (v w : Person) (i d : Prop) := v=«rabbi-elazar-b-pedat» ∧ w=«rabbi-eliezer-b-hyrcanus» ∧ (i ∨ d)

theorem criterion (i d : Prop) :
    test «rabbi-elazar-b-pedat» «rabbi-eliezer-b-hyrcanus» i d ∧ ¬test «rabbi-elazar-b-pedat» «rabbi-eliezer-b-hyrcanus» i False ↔ ¬i ∧ d := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

theorem boundary (i : Prop) :
    (test «rabbi-elazar-b-pedat» «rabbi-eliezer-b-hyrcanus» i True ↔ test «rabbi-elazar-b-pedat» «rabbi-eliezer-b-hyrcanus» i False) ↔ i := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-eliezer-b-hyrcanus»] at * <;> grind

end Talmud.HandMethodAttribution

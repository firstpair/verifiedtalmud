import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 2:3:8. The night observation of Rabbi Abbahu is reconciled with Rabbi Eleazar’s rule by custody or prior donning.
MODEL: Let c mark custody instead of wearing, d earlier daytime donning, and r a ban restricted to new donning. Test compatibility of the observed possession with each reading.
-/
namespace Talmud.NightTefillinObservation
open Catalog

def test (v w : Person) (c d r : Prop) := v=«rabbi-abahu» ∧ w=«rabbi-elazar-b-pedat» ∧ (c ∨ d ∧ r)

theorem criterion (c d : Prop) :
    test «rabbi-abahu» «rabbi-elazar-b-pedat» c d False ∧ test «rabbi-abahu» «rabbi-elazar-b-pedat» c d True ↔ c := by
  simp [test,«rabbi-abahu»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (c d : Prop) :
    test «rabbi-abahu» «rabbi-elazar-b-pedat» c d True ∧ ¬test «rabbi-abahu» «rabbi-elazar-b-pedat» c d False ↔ ¬c ∧ d := by
  simp [test,«rabbi-abahu»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.NightTefillinObservation

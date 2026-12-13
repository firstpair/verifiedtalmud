import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 6:6:2. Elazar includes even the calf in Meir’s case. Yose proposes Yoḥanan’s distinction between a calf and a defective animal.
MODEL: Test whether susceptibility to confusion can alone classify the two examples with the intended opposite outcomes. Leave the disputed explanation of the calf open.
-/
namespace Talmud.CalfCounterexampleScope
open Catalog

def test (v : Person) (calf : Prop) (calfConfusable defectConfusable : Prop) := v=«rabbi-elazar-b-pedat» ∧ calf ∨ v=«rabbi-yochanan-b-napacha» ∧ (calf ∧ calfConfusable ∨ ¬calf ∧ defectConfusable)

theorem criterion (c d : Prop) :
    (∀ a : Prop, test «rabbi-elazar-b-pedat» a c d ↔ test «rabbi-yochanan-b-napacha» a c d) ↔ c ∧ ¬d := by
  constructor
  · intro h
    have x := h True
    have y := h False
    simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind
  · intro h a
    simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (c d : Prop) (_h : c ↔ d) :
    (test «rabbi-elazar-b-pedat» True c d ↔ test «rabbi-yochanan-b-napacha» True c d) ↔ ¬(test «rabbi-elazar-b-pedat» False c d ↔ test «rabbi-yochanan-b-napacha» False c d) := by
  simp [test,«rabbi-elazar-b-pedat»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.CalfCounterexampleScope

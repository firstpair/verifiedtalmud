import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 7:1:4. Eleazar questions how a sale can fail despite access to heave. Yoḥanan cites a parallel with access and no effective sale.
MODEL: Represent the question as testing a proposed implication rather than a final assertion by Eleazar. Compare with the counterexample’s pattern.
-/
namespace Talmud.HeaveAndSalePower
open Catalog

def test (v : Person) (access sale : Prop) := v=«rabbi-yochanan-b-napacha» ∧ access ∧ ¬sale ∨ v=«rabbi-elazar-b-pedat» ∧ (access → sale)

theorem criterion (a s : Prop) :
    test «rabbi-yochanan-b-napacha» a s ↔ ¬test «rabbi-elazar-b-pedat» a s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (a s : Prop) :
    test «rabbi-elazar-b-pedat» a True ∧ ¬test «rabbi-elazar-b-pedat» a s ↔ test «rabbi-yochanan-b-napacha» a s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.HeaveAndSalePower

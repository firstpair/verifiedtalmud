import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 90a:12-13. Rav’s consecration without intent is contrasted with a preventive decree.
MODEL: Assume displaced overflow once inside the vessel. Compare treating the overflow as sacred under automatic consecration or because of intent or decree, without identifying Ravina.
-/
namespace Talmud.ServiceOverflowInference
open Catalog

def test (v : Person) (a i d : Prop) := v=«rav» ∧ ((a ∨ i ∨ d))

theorem criterion (i d : Prop) :
    test «rav» True i d ∧ ¬test «rav» False i d ↔ ¬i ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (a i : Prop) :
    test «rav» a i True ∧ ¬test «rav» a i False ↔ ¬a ∧ ¬i := by
  simp [test] at * <;> grind

end Talmud.ServiceOverflowInference

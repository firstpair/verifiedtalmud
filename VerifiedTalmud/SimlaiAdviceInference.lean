import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 69a:6-7. The inference from Rabbi Simlai’s advice to Rabbi Tarfon’s prospective permission turns on the Jubilee condition.
MODEL: Assume the two proposed explanations exhaust the advice. The alternative requires an institution unavailable without the Jubilee.
-/
namespace Talmud.SimlaiAdviceInference
open Catalog

def test (v w : Person) (p a j : Prop) := v=«rabbi-simlai» ∧ w=«rabbi-tarfon» ∧ ((p ∨ a) ∧ (a → j))

theorem criterion (p a : Prop) (h : test «rabbi-simlai» «rabbi-tarfon» p a False) :
    p ∧ ¬a ∧ ¬test «rabbi-simlai» «rabbi-tarfon» False a True := by
  simp [test,«rabbi-simlai»,«rabbi-tarfon»] at * <;> grind

theorem boundary (a j : Prop) :
    test «rabbi-simlai» «rabbi-tarfon» False a j ∧ test «rabbi-simlai» «rabbi-tarfon» True a j ↔ a ∧ j := by
  simp [test,«rabbi-simlai»,«rabbi-tarfon»] at * <;> grind

end Talmud.SimlaiAdviceInference

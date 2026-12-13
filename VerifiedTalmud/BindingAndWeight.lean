import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 41b:20. Rabbi gives unity as the purpose of binding. Eleazar son of Shimon seeks weight.
MODEL: Test availability of each stated purpose only. Use an unspecified minimum effective weight without a physical prediction.
-/
namespace Talmud.BindingAndWeight
open Catalog

def test (v : Person) (united : Prop) (weight required : Nat) := v=«rabi» ∧ united ∨ v=«rabbi-elazar-b-shimon» ∧ required≤weight

theorem criterion (u : Prop) (w r : Nat) :
    test «rabi» u w r ∧ ¬test «rabbi-elazar-b-shimon» u w r ↔ u ∧ w<r := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (u : Prop) (w r k : Nat) (_h : test «rabi» u w r) (_l : ¬test «rabbi-elazar-b-shimon» u w r) :
    test «rabbi-elazar-b-shimon» u (w+k) r ↔ r-w≤k := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.BindingAndWeight

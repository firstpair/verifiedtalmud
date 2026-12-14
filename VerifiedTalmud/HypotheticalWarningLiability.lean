import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 81b:9-10. Rabbi Yohanan and Reish Lakish differ on whether an exemption under warning bars payment without that warning.
MODEL: Assume an independent monetary obligation and no actual warning for the severe offense. A flag records whether warning would have removed the monetary duty. Model only that ground for exemption.
-/
namespace Talmud.HypotheticalWarningLiability
open Catalog

def test (v : Person) (d : Prop) (x : Nat) := 0<x ∧ (v=«rabbi-yochanan-b-napacha» ∨ v=«rabbi-shimon-b-lakish» ∧ ¬d)

theorem criterion (d : Prop) (x : Nat) :
    test «rabbi-yochanan-b-napacha» d x ∧ ¬test «rabbi-shimon-b-lakish» d x ↔ 0<x ∧ d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

theorem boundary (d : Prop) (x y : Nat) (h : test «rabbi-yochanan-b-napacha» d x) (k : ¬test «rabbi-shimon-b-lakish» d x) :
    test «rabbi-yochanan-b-napacha» d (x+y) ∧ ¬test «rabbi-shimon-b-lakish» d (x+y) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at * <;> grind

end Talmud.HypotheticalWarningLiability

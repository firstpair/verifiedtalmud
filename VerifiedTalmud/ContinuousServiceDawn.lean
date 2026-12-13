import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 19b:17. Rabbi renews sanctification at morning. Rabbi Elazar son of Rabbi Shimon permits reliance on the initial act even for ten days.
MODEL: Assume uninterrupted service with the initial act completed. Test elapsed dawns only through ten.
-/
namespace Talmud.ContinuousServiceDawn
open Catalog

def test (v : Person) (dawns renewals : Nat) := dawns≤10 ∧ (v=«rabi» ∧ dawns≤renewals ∨ v=«rabbi-elazar-b-shimon»)

theorem criterion (d r : Nat) :
    test «rabbi-elazar-b-shimon» d r ∧ ¬test «rabi» d r ↔ r<d ∧ d≤10 := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

theorem boundary (d r k : Nat) (h : test «rabbi-elazar-b-shimon» d r) :
    test «rabi» d (r+k) ↔ d-r≤k := by
  simp [test,«rabi»,«rabbi-elazar-b-shimon»] at * <;> grind

end Talmud.ContinuousServiceDawn

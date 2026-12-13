import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 91b:8. Reish Lakish reconciles the two descriptions by distinguishing rising from subsequent healing.
MODEL: Use ordered time stages with a single transition to health. The first observation is after rising and before healing, the second from healing onward.
-/
namespace Talmud.ResurrectionHealingOrder
open Catalog

def test (v : Person) (r a h b : Nat) := v=«rabbi-shimon-b-lakish» ∧ (r≤a ∧ a<h ∧ h≤b)

theorem criterion (r a h b : Nat) (q : test «rabbi-shimon-b-lakish» r a h b) :
    a<b ∧ ¬test «rabbi-shimon-b-lakish» r b h a := by
  simp [test] at * <;> grind

theorem boundary (r a h b k : Nat) (q : test «rabbi-shimon-b-lakish» r a h b) :
    test «rabbi-shimon-b-lakish» r a (h+k) b ↔ k≤b-h := by
  simp [test] at * <;> grind

end Talmud.ResurrectionHealingOrder

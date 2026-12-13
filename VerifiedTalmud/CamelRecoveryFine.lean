import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 1:6:5. Reish Lakish imposes a double fine with a view to recovering the camel. A later report specifies the intermediary.
MODEL: Model double as twice the selling price and compare it with repurchase at a premium. Assume recovery avoids paying the fine. Leave the party disputed.
-/
namespace Talmud.CamelRecoveryFine
open Catalog

def test (v : Person) (price premium : Nat) := v=«rabbi-shimon-b-lakish» ∧ price+premium<2*price

theorem criterion (p q : Nat) :
    test «rabbi-shimon-b-lakish» p q ↔ q<p := by
  simp [test] at * <;> grind

theorem boundary (p q k : Nat) (_h : test «rabbi-shimon-b-lakish» p q) :
    ¬test «rabbi-shimon-b-lakish» p (q+k) ↔ p-q≤k := by
  simp [test] at * <;> grind

end Talmud.CamelRecoveryFine

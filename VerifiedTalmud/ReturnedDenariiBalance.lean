import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 1:1:7. Resh Lakish requires removal of the benefit after one coin is retained and the others sent back.
MODEL: Use equal-value denarii and treat the retained coin as the benefit at issue. No general identification of the addressee with a particular Judah the Patriarch.
-/
namespace Talmud.ReturnedDenariiBalance
open Catalog

def test (v : Person) (t r b : Nat) := v=«rabbi-shimon-b-lakish» ∧ (t=r+1 ∧ r+b=t)

theorem criterion (t r b : Nat) (q : test «rabbi-shimon-b-lakish» t r b) :
    b=1 ∧ t-r=b := by
  simp [test] at * <;> grind

theorem boundary (t r b k : Nat) (q : test «rabbi-shimon-b-lakish» t r b) :
    test «rabbi-shimon-b-lakish» (t+k) (r+k) b ∧ (test «rabbi-shimon-b-lakish» (t+k) r b ↔ k=0) := by
  simp [test] at * <;> grind

end Talmud.ReturnedDenariiBalance

import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 20a:11. Reish Lakish reports the single-day Shavuot analogy specifically for distant news.
MODEL: Use consecutive calendar day indices starting with receipt at r and let t be a day of observance. Count occupied dates only, without specifying fractions of a day or a distance test.
-/
namespace Talmud.RemoteTidingsInterval
open Catalog

def test (v : Person) (r t : Nat) := v=«rabbi-shimon-b-lakish» ∧ (r≤t ∧ t<r+1)

theorem criterion (r t u : Nat) (h : test «rabbi-shimon-b-lakish» r t) (k : test «rabbi-shimon-b-lakish» r u) :
    t=u ∧ ¬test «rabbi-shimon-b-lakish» r (t+1) := by
  simp [test] at * <;> omega

theorem boundary (r t a b : Nat) (h : test «rabbi-shimon-b-lakish» r t) :
    test «rabbi-shimon-b-lakish» (r+a) (t+b) ↔ a=b := by
  simp [test] at * <;> omega

end Talmud.RemoteTidingsInterval

import VerifiedTalmud.Catalog

/-!
SOURCE: Moed Katan 25a:5. Shimon ben Elazar makes presence at the moment of death a ground for rending garments.
MODEL: Use inclusive attendance intervals on an integer time grid. Do not exclude other grounds.
-/
namespace Talmud.PresenceAtDeparture
open Catalog

def test (v : Person) (arrival departure moment : Nat) := v=«rabbi-shimon-b-elazar» ∧ arrival≤moment ∧ moment≤departure

theorem criterion (a b c d n : Nat) :
    test «rabbi-shimon-b-elazar» a b n ∧ test «rabbi-shimon-b-elazar» c d n ↔ test «rabbi-shimon-b-elazar» (max a c) (min b d) n := by
  simp [test] at * <;> grind

theorem boundary (a b n : Nat) (_h : test «rabbi-shimon-b-elazar» a b n) :
    ¬test «rabbi-shimon-b-elazar» (a+1) b n ∨ ¬test «rabbi-shimon-b-elazar» a (b-1) n ↔ n=a ∨ n=b := by
  simp [test] at * <;> grind

end Talmud.PresenceAtDeparture

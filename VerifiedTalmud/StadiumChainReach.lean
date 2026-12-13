import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 5:1:6. Resh Lakish’s example joins Bet Maon through an intermediate settlement.
MODEL: Measure two consecutive gaps in common subdivisions against the seventy-and-remainder allowance h. Restrict to a straight chain.
-/
namespace Talmud.StadiumChainReach
open Catalog

def test (v : Person) (h a b : Nat) := v=«rabbi-shimon-b-lakish» ∧ (a≤h ∧ b≤h)

theorem criterion (h a b : Nat) (q : test «rabbi-shimon-b-lakish» h a b) :
    a+b≤2*h ∧ (a+b=2*h ↔ a=h ∧ b=h) := by
  simp [test] at * <;> grind

theorem boundary (h a b : Nat) (q : a≤h) :
    test «rabbi-shimon-b-lakish» h a b ∧ h<a+b ↔ h-a<b ∧ b≤h := by
  simp [test] at * <;> grind

end Talmud.StadiumChainReach

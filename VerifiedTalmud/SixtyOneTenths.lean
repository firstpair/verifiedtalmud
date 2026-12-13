import VerifiedTalmud.Catalog

namespace Talmud.SixtyOneTenths
open Catalog

/- SOURCE: Menachot 103b:12–15.
MODELING: Model Rabbi Yehuda's one-less-than-sixty-one bound per vessel. Do not take that bound alone as specifying how to distribute the total or as answering Rabbi Shimon's mixing objection. -/

def bound (p : Person) (firstAmount : Nat) (secondAmount : Nat) (cap : Nat) := p=«rabbi-yehudah-b-ilai» ∧ cap+1=61 ∧ firstAmount≤cap ∧ secondAmount≤cap

def sumTest (firstAmount : Nat) (secondAmount : Nat) := firstAmount+secondAmount=61

theorem bothNeeded (firstAmount : Nat) (secondAmount : Nat) (cap : Nat) : bound «rabbi-yehudah-b-ilai» firstAmount secondAmount cap → sumTest firstAmount secondAmount → firstAmount>0 ∧ secondAmount>0 := by
  unfold bound sumTest at *
  grind

theorem maximumFirstVessel (firstAmount : Nat) (secondAmount : Nat) (cap : Nat) : bound «rabbi-yehudah-b-ilai» firstAmount secondAmount cap → sumTest firstAmount secondAmount → (firstAmount=cap ↔ secondAmount=1) := by
  unfold bound sumTest at *
  grind

end Talmud.SixtyOneTenths

import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 37b:17. Reish Lakish derives full damages for sacred property by restricting the ordinary reduction.
MODEL: Use half-unit awards against integral damage. Apply the reduction only to an innocuous animal and a private peer.
-/
namespace Talmud.PeerDiscountCarveout
open Catalog

def test (v : Person) (i p : Prop) (d x : Nat) := v=«rabbi-shimon-b-lakish» ∧ ((i ∧ p ∧ x=d ∨ ¬(i ∧ p) ∧ x=2*d))

theorem criterion (i : Prop) (d x : Nat) (h : test «rabbi-shimon-b-lakish» i True d x) :
    ¬test «rabbi-shimon-b-lakish» i False d x ↔ i ∧ 0<d := by
  simp [test] at * <;> grind

theorem boundary (p : Prop) (d x y : Nat) (h : test «rabbi-shimon-b-lakish» True p d x) (q : test «rabbi-shimon-b-lakish» False p d y) :
    y-x=d ↔ p ∨ d=0 := by
  simp [test] at * <;> grind

end Talmud.PeerDiscountCarveout

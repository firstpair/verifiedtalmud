import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 63b:1-2. The two Adar rulings are distinguished by knowledge of intercalation.
MODEL: Assume an intercalated year with distinct ordered starts. Count remaining prohibition before the selected new moon, ignoring other possible intent.
-/
namespace Talmud.AdarAwarenessInterval
open Catalog

def test (k : Prop) (x y t : Nat) := x<y ∧ (k ∧ t<y ∨ ¬k ∧ t<x)

theorem criterion (x y t : Nat) :
    test True x y t ∧ ¬test False x y t ↔ x≤t ∧ t<y := by
  simp [test] at * <;> omega

theorem boundary (x y t : Nat) (h : test False x y t) :
    y-t=(x-t)+(y-x) ∧ test True x y t := by
  simp [test] at * <;> omega

end Talmud.AdarAwarenessInterval

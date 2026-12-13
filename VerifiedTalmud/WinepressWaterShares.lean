import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 60a:12. Rav restricts customary wine dilution to the time of the presses.
MODEL: Use the local half, third or quarter as the water fraction of the finished mixture. Compare possible customs, not a license to choose among them in one town.
-/
namespace Talmud.WinepressWaterShares
open Catalog

def test (v : Person) (s : Prop) (w a : Nat) := v=«rav» ∧ (s ∧ 0<a ∧ (w+a=2*a ∨ w+a=3*a ∨ w+a=4*a))

theorem criterion (s : Prop) (w a : Nat) :
    test «rav» s w a ↔ s ∧ 0<a ∧ (w=a ∨ w=2*a ∨ w=3*a) := by
  simp [test] at * <;> grind

theorem boundary (s : Prop) (w a b : Nat) (h : test «rav» s w a) (q : test «rav» s w b) :
    a≤3*b ∧ (a=3*b ↔ a=w ∧ 3*b=w) := by
  simp [test] at * <;> grind

end Talmud.WinepressWaterShares

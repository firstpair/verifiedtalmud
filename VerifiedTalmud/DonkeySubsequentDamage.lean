import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 19b:17. Rav Yehuda awards full bread damage and half basket damage, explained by the basket breaking only afterward.
MODEL: Use doubled money and compare the simultaneous full-damage objection.
-/
namespace Talmud.DonkeySubsequentDamage
open Catalog

def test (v : Person) (b k p : Nat) := v=«rav-yehudah-b-yechezkel» ∧ (p=2*b+k)

theorem criterion (b k p : Nat) (h : test «rav-yehudah-b-yechezkel» b k p) :
    2*(b+k)-p=k ∧ (p=2*(b+k) ↔ k=0) := by
  simp [test] at * <;> grind

theorem boundary (b c j k p : Nat) (h : test «rav-yehudah-b-yechezkel» b k p) (q : test «rav-yehudah-b-yechezkel» c j p) (r : b≤c) :
    k=j+2*(c-b) := by
  simp [test] at * <;> grind

end Talmud.DonkeySubsequentDamage

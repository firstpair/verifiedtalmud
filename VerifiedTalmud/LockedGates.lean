import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 24a:4-7. Rava invokes Rabbi Zeira’s single majority even with locked gates.
MODEL: Use the English nine-store example as the entire candidate set. Reclassification tests numerical robustness alone.
-/
namespace Talmud.LockedGates
open Catalog

def test (v : Person) (good other : Nat) := v=«rav-zera» ∧ other<good

theorem change (g b k : Nat) (h : k≤g) :
    test «rav-zera» (g-k) (b+k) ↔ b+2*k<g := by
  simp [test] at * <;> omega

theorem nineStores (k : Nat) :
    test «rav-zera» (9-k) (1+k) ↔ k≤3 := by
  simp [test] at * <;> omega

end Talmud.LockedGates

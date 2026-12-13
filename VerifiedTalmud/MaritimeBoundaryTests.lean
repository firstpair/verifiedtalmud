import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 6:1:22. Rabbi Yehuda’s rule includes islands opposite the Land against the earlier maritime line rule.
MODEL: For islands opposite the Land only, consider an ideal transect with distance x increasing seaward and proposed boundary b. Let j select Rabbi Yehuda. Exclude the exact line, whose treatment is not stated.
-/
namespace Talmud.MaritimeBoundaryTests
open Catalog

def test (v : Person) (j : Prop) (x b : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (x≠b ∧ (j ∨ x<b))

theorem criterion (x b : Nat) :
    test «rabbi-yehudah-b-ilai» True x b ∧ ¬test «rabbi-yehudah-b-ilai» False x b ↔ b<x := by
  simp [test] at * <;> grind

theorem boundary (x b k : Nat) (q : test «rabbi-yehudah-b-ilai» False x b) :
    test «rabbi-yehudah-b-ilai» True (x+k) b ∧ ¬test «rabbi-yehudah-b-ilai» False (x+k) b ↔ b-x<k := by
  simp [test] at * <;> grind

end Talmud.MaritimeBoundaryTests

import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 4:1:2. Rabbi Yehuda explains the shorter allowance as the person and three cubits within the discussion of four versus two thousand.
MODEL: Take a displacement x in one direction and compare upper bounds only. Treat the personal portion within four as one, without deriving a conversion for body size.
-/
namespace Talmud.DisplacedPersonAllowance
open Catalog

def test (v : Person) (r : Prop) (x : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (((r ∧ x≤2000) ∨ (¬r ∧ x≤1+3)))

theorem criterion (x : Nat) :
    test «rabbi-yehudah-b-ilai» True x ∧ ¬test «rabbi-yehudah-b-ilai» False x ↔ 5≤x ∧ x≤2000 := by
  simp [test] at * <;> grind

theorem boundary (x k : Nat) (q : test «rabbi-yehudah-b-ilai» False x) :
    test «rabbi-yehudah-b-ilai» True (x+k) ∧ ¬test «rabbi-yehudah-b-ilai» False (x+k) ↔ 4-x<k ∧ k≤2000-x := by
  simp [test] at * <;> grind

end Talmud.DisplacedPersonAllowance

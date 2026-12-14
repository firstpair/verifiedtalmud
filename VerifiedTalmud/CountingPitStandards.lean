import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 90b:3. The first view sets two pits for counting while Others require five.
MODEL: Use natural counts with purpose fixed at counting, comparing planting only because its threshold is also two.
-/
namespace Talmud.CountingPitStandards
open Catalog

def test (strict : Prop) (n : Nat) := 2≤n ∧ (strict → 5≤n)

theorem criterion (n : Nat) :
    test False n ∧ ¬test True n ↔ n=2 ∨ n=3 ∨ n=4 := by
  simp [test] at * <;> grind

theorem boundary (n k : Nat) (q : test False n) (r : ¬test True n) :
    (test True (n+k) ↔ 5-n≤k) ∧ 1≤5-n ∧ 5-n≤3 := by
  simp [test] at * <;> grind

end Talmud.CountingPitStandards

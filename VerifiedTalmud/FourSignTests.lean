import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 1:1:11. Rabbi Huna requires all four signs and Rabbi Yohanan initially says even one.
MODEL: Count distinct signs before the qualification by Rabbi Bun. This models a textual classification only.
-/
namespace Talmud.FourSignTests
open Catalog

def test (v : Person) (n : Nat) := n≤4 ∧ (v=«rebbi-huna» ∧ 4≤n ∨ v=«rabbi-yochanan-b-napacha» ∧ 1≤n)

theorem criterion (n : Nat) :
    test «rabbi-yochanan-b-napacha» n ∧ ¬test «rebbi-huna» n ↔ 1≤n ∧ n≤3 := by
  simp [test,«rebbi-huna»,«rabbi-yochanan-b-napacha»] at * <;> grind

theorem boundary (n k : Nat) (h : test «rabbi-yochanan-b-napacha» n) :
    test «rebbi-huna» (n+k) ↔ k=4-n := by
  simp [test,«rebbi-huna»,«rabbi-yochanan-b-napacha»] at * <;> grind

end Talmud.FourSignTests

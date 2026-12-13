import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Beitzah 4:2:1. Rabbi Yehuda classifies the enclosure by proximity and Rabbi Yose by key access within the boundary.
MODEL: Fix the Sabbath boundary condition. Collected wood needs neither disputed route.
-/
namespace Talmud.ScatteredCorralWood
open Catalog

def test (v : Person) (c n k : Prop) := c ∨ (v=«rabbi-yehudah-b-ilai» ∧ n ∨ v=«rabbi-yose-b-chalafta» ∧ k)

theorem criterion (c n k : Prop) :
    test «rabbi-yehudah-b-ilai» c n k ∧ ¬test «rabbi-yose-b-chalafta» c n k ↔ ¬c ∧ n ∧ ¬k := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (c n k : Prop) :
    (test «rabbi-yehudah-b-ilai» c n k ↔ test «rabbi-yose-b-chalafta» c n k) ↔ c ∨ (n ↔ k) := by
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.ScatteredCorralWood

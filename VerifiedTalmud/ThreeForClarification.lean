import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 2:5:4. Rabbi Ḥiyya bar Abba reads David’s question as legal and explains the three by a minimum for clarification.
MODEL: Test numerical sufficiency only, distinguishing clarification from attribution to the king.
-/
namespace Talmud.ThreeForClarification
open Catalog

def test (v : Person) (n : Nat) := (v=«rabbi-chiyya-b-abba» ∨ v=«king-david») ∧ 3≤n

theorem criterion (n : Nat) :
    test «rabbi-chiyya-b-abba» n ∧ ¬test «king-david» (n-1) ↔ n=3 := by
  simp [test,«rabbi-chiyya-b-abba»,«king-david»] at * <;> grind

theorem boundary (n k : Nat) (h : test «rabbi-chiyya-b-abba» n) :
    test «king-david» (n-k) ↔ k≤n-3 := by
  simp [test,«rabbi-chiyya-b-abba»,«king-david»] at * <;> grind

end Talmud.ThreeForClarification

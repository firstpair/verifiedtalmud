import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 28a:11-12. Rav Pappa revises the pairing behind a weighing report challenged by five fish out of seven going to Rabbi Hiyya.
MODEL: Count fish, not weight. Bound any single other share by the remaining fish, without assuming who received them.
-/
namespace Talmud.SevenFishCorrection
open Catalog

def test (v w : Person) (o x : Nat) := v=«rav-pappa» ∧ w=«rabbi-chiyya» ∧ (5+o+x=7)

theorem criterion (o x : Nat) (h : test «rav-pappa» «rabbi-chiyya» o x) :
    3≤5-o ∧ (5-o=3 ↔ x=0) := by
  simp [test,«rav-pappa»,«rabbi-chiyya»] at * <;> grind

theorem boundary (o x k : Nat) (h : test «rav-pappa» «rabbi-chiyya» o x) (q : k≤5) :
    (5-k=o+k) → o=1 ∧ k=2 := by
  simp [test,«rav-pappa»,«rabbi-chiyya»] at * <;> grind

end Talmud.SevenFishCorrection

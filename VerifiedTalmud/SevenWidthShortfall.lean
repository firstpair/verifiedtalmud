import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 16b:12-13. Rabbi Ami combines a board over four handbreadths with a strict gap below three to obtain seven.
MODEL: Use n positive units per handbreadth, board width b and gap g. Test effective width at least seven under the stated joining rule only.
-/
namespace Talmud.SevenWidthShortfall
open Catalog

def test (v : Person) (n b g : Nat) := v=«rabbi-ammi» ∧ (0<n ∧ g<3*n ∧ 7*n≤b+g)

theorem criterion (n b g : Nat) (q : test «rabbi-ammi» n b g) :
    4*n<b ∧ (b=4*n+1 → g+1=3*n) := by
  simp [test] at * <;> grind

theorem boundary (n b : Nat) (q : 0<n) :
    test «rabbi-ammi» n b (3*n-1) ↔ 4*n<b := by
  simp [test] at * <;> grind

end Talmud.SevenWidthShortfall

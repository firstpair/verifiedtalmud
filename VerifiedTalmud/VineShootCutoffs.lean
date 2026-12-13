import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 81b:9. Rabbi Yitzhak of Migdal gives a festival window and Rav Kahana thirty days.
MODEL: Use days elapsed before the tenth of Tishrei, counting the current day in both windows. Do not select a Kahana namesake.
-/
namespace Talmud.VineShootCutoffs
open Catalog

def test (d : Nat) := d<30 ∧ ¬(d≤9)

theorem criterion (d : Nat) :
    test d ↔ 10≤d ∧ d≤29 := by
  simp [test] at * <;> grind

theorem boundary (d k : Nat) (h : test d) :
    test (d+k) ↔ k<30-d := by
  simp [test] at * <;> grind

end Talmud.VineShootCutoffs

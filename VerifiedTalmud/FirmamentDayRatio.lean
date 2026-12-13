import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:1:22. Rabbi Yehuda’s comparison relates a four-mil walk to forty mil per day for the traversal interval.
MODEL: Use the text’s idealized constant rate with durations in common units. Let t be time for four mil and d for forty. This formalizes a ratio in the passage, not astronomy.
-/
namespace Talmud.FirmamentDayRatio
open Catalog

def test (v : Person) (t d : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (40*t=4*d ∧ 0<d)

theorem criterion (t d : Nat) (h : test «rabbi-yehudah-b-ilai» t d) :
    d=10*t ∧ 0<t ∧ d-t=9*t := by
  simp [test] at * <;> grind

theorem boundary (t d k : Nat) (h : test «rabbi-yehudah-b-ilai» t d) :
    test «rabbi-yehudah-b-ilai» (t+k) (d+10*k) ∧ (test «rabbi-yehudah-b-ilai» (t+k) (d+k) ↔ k=0) := by
  simp [test] at * <;> grind

end Talmud.FirmamentDayRatio

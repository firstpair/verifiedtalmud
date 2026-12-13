import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:2:1. Rabbi Yehuda limits the special sea blessing to seeing the Great Sea at intervals.
MODEL: Use a positive symbolic interval with elapsed time since the most recent sighting. The Mishnah here supplies no numerical duration.
-/
namespace Talmud.GreatSeaReturnGap
open Catalog

def test (v : Person) (b a n : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (0<n ∧ a+n≤b)

theorem criterion (a b c n : Nat) (h : test «rabbi-yehudah-b-ilai» b a n) (k : test «rabbi-yehudah-b-ilai» c b n) :
    a+2*n≤c ∧ test «rabbi-yehudah-b-ilai» c a n := by
  simp [test] at * <;> grind

theorem boundary (a b c n : Nat) (h : test «rabbi-yehudah-b-ilai» c a n) (q : b≤c) :
    ¬test «rabbi-yehudah-b-ilai» c b n ↔ c-b<n := by
  simp [test] at * <;> grind

end Talmud.GreatSeaReturnGap

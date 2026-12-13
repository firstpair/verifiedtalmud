import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 26a:11-12. Rabbi Yehuda sets four hours for morning prayer and, in the parenthetical text, seven for additional prayer.
MODEL: Take the limits as inclusive end times with nonnegative durations. Test uninterrupted performance in that order, ignoring other constraints.
-/
namespace Talmud.TwoPrayerDeadlines
open Catalog

def test (v : Person) (start morning additional : Nat) := v=«rabbi-yehudah-b-ilai» ∧ start+morning≤4 ∧ start+morning+additional≤7

theorem criterion (s m a : Nat) :
    test «rabbi-yehudah-b-ilai» s m a ↔ s+m≤4 ∧ a≤7-(s+m) := by
  simp [test] at * <;> grind

theorem boundary (s m a k : Nat) (h : test «rabbi-yehudah-b-ilai» s m a) :
    test «rabbi-yehudah-b-ilai» (s+k) m a ↔ k≤min (4-s-m) (7-s-m-a) := by
  simp [test] at * <;> grind

end Talmud.TwoPrayerDeadlines

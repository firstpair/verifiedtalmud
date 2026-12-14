import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 2b:17-19. Rabbi Meir answers Rabbi Yehuda’s daylight objection by changing the twilight convention.
MODEL: For each convention test whether the immersion marker falls strictly before its threshold. No numerical duration or claim to observe the instant is needed.
-/
namespace Talmud.TwilightObjectionGap
open Catalog

def test (v : Person) (i m y : Nat) := v=«rabbi-meir» ∧ i<m ∨ v=«rabbi-yehudah-b-ilai» ∧ i<y

theorem criterion (i m y : Nat) :
    test «rabbi-yehudah-b-ilai» i m y ∧ ¬test «rabbi-meir» i m y ↔ m≤i ∧ i<y := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (i m y : Nat) (q : test «rabbi-yehudah-b-ilai» i m y) (k : ¬test «rabbi-meir» i m y) :
    m<y ∧ i-m<y-m := by
  simp [test,«rabbi-meir»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.TwilightObjectionGap

import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 129a:5-6. Abaye gives three days and Rava reports seven in Rav Yehuda’s name. Nehardea differentiates the periods.
MODEL: Compare day numbers only with the middle band in the later discussion. No medical conclusions.
-/
namespace Talmud.ThreeSevenWindows
open Catalog

def test (v : Person) (day : Nat) := 0<day ∧ day≤(if v=«abaye» then 3 else 7)

theorem middle (d : Nat) :
    (test «rav-yehudah-b-yechezkel» d ∧ ¬test «abaye» d) ↔ 4≤d ∧ d≤7 := by
  simp [test,«abaye»,«rav-yehudah-b-yechezkel»] at * <;> omega

theorem uncertainDate (d e : Nat) (h : d≤e) :
    (∀ t, d≤t → t≤e → test «rav-yehudah-b-yechezkel» t ∧ ¬test «abaye» t) ↔ 4≤d ∧ e≤7 := by
  constructor
  · intro f; have a:=(middle d).mp (f d (Nat.le_refl _) h); have b:=(middle e).mp (f e h (Nat.le_refl _)); omega
  · intro p t x y; rw [middle]; omega

end Talmud.ThreeSevenWindows

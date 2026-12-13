import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 11b:20. A student speaking in Rabbi Yishmael’s name limits the school dispute by width and Rabbi Akiva places it in both bands.
MODEL: Compare disputed status only for narrow and wider cases away from the exact four-cubit boundary, assuming a positive width no greater than ten.
-/
namespace Talmud.AlleyReportWidths
open Catalog

def test (v : Person) (w : Nat) := (v=«rabbi-yishmael-b-elisha» ∧ 4<w ∧ w≤10) ∨ (v=«rabbi-akiva» ∧ 0<w ∧ w≤10 ∧ w≠4)

theorem criterion (w : Nat) :
    test «rabbi-akiva» w ∧ ¬test «rabbi-yishmael-b-elisha» w ↔ 0<w ∧ w<4 := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (w k : Nat) (h : test «rabbi-akiva» w) (q : ¬test «rabbi-yishmael-b-elisha» w) :
    test «rabbi-yishmael-b-elisha» (w+k) ↔ 5-w≤k ∧ k≤10-w := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.AlleyReportWidths

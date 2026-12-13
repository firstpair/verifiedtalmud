import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 97b:11. Rav Ashi allows an unspecified resting place in the overshoot case.
MODEL: Model the four and eight examples by a threshold of four and a planned upper bound unless the landing point is open. This is a diagnostic model only.
-/
namespace Talmud.DistanceIntent
open Catalog

def test (v : Person) (plan actual : Nat) (anywhere : Prop) := v=«rav-ashi» ∧ actual≥4 ∧ (actual≤plan ∨ anywhere)

theorem needed (p a : Nat) :
    test «rav-ashi» p a True ∧ ¬test «rav-ashi» p a False ↔ a≥4 ∧ p<a := by
  simp [test] at * <;> omega

theorem reverse (p a : Nat) (h : 4≤p) (k : p<a) :
    test «rav-ashi» a p False ∧ ¬test «rav-ashi» p a False ∧ test «rav-ashi» p a True := by
  simp [test] at * <;> omega

end Talmud.DistanceIntent

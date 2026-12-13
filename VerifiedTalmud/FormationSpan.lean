import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 30a:19. Rabbi Yishmael distinguishes forty-one and eighty-one. The Sages give forty-one for both.
MODEL: Compare the two historical thresholds without a biological assertion.
-/
namespace Talmud.FormationSpan
open Catalog

def test (v : Person) (female : Bool) (day : Nat) := (if v=«rabbi-yishmael-b-elisha» ∧ female then 81 else 41)≤day

theorem window (d : Nat) :
    (test «rabbi-yishmael-b-elisha» false d ∧ ¬test «rabbi-yishmael-b-elisha» true d) ↔ 41≤d ∧ d<81 := by
  simp [test] at * <;> omega

theorem shift (d : Nat) :
    test «rabbi-yishmael-b-elisha» false d ↔ test «rabbi-yishmael-b-elisha» true (d+40) := by
  simp [test] at * <;> omega

end Talmud.FormationSpan

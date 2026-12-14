import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 7b:14-15. The response invokes Rabbi Yishmael son of Rabbi Yohanan ben Beroka’s new-year onset of Jubilee.
MODEL: Compare a new obligation beginning at the evening boundary with an existing one already in force. Assume continuing applicability after onset. The comparison addresses the objection to counting the dates.
-/
namespace Talmud.JubileeEveningChallenge
open Catalog

def test (v : Person) (t j e : Nat) := v=«rabbi-yishmael-b-yohanan-b-berokah» ∧ (t≤e ∧ j=e)

theorem criterion (t j e : Nat) (h : test «rabbi-yishmael-b-yohanan-b-berokah» t j e) :
    (t<j ↔ t≠e) ∧ ¬(e<t ∨ e<j) := by
  simp [test] at * <;> grind

theorem boundary (t j e k : Nat) (h : test «rabbi-yishmael-b-yohanan-b-berokah» t j e) (q : 0<k) :
    t≤e ∧ ¬test «rabbi-yishmael-b-yohanan-b-berokah» t (j+k) e := by
  simp [test] at * <;> grind

end Talmud.JubileeEveningChallenge

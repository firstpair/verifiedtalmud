import VerifiedTalmud.Catalog
/-! 94b:11. Four nonnegative counts for Rabbi Yishmael’s four corners. Test coverage when there are four placements in all. -/
namespace Talmud.FourCornerQuota
open Catalog

def fulfilled (p : Person) (a b c d : Nat) :=
  p = «rabbi-yishmael-b-elisha» ∧ a+b+c+d = 4 ∧ 0<a ∧ 0<b ∧ 0<c ∧ 0<d


theorem unique (a b c d : Nat) :
    fulfilled «rabbi-yishmael-b-elisha» a b c d ↔ a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by simp [fulfilled]; omega

theorem repetition (a b c d : Nat) (h : a+b+c+d = 4) :
    ¬fulfilled «rabbi-yishmael-b-elisha» a b c d ↔ 1 < a ∨ 1 < b ∨ 1 < c ∨ 1 < d := by simp [fulfilled]; omega

end Talmud.FourCornerQuota

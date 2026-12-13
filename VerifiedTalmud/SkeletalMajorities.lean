import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 52b:7-8. Rabbi Yehoshua reconciles the schools by distinguishing majority of stature from majority by count.
MODEL: Hold the quarter-volume prerequisite fixed. Use independent total and included amounts for height and count.
-/
namespace Talmud.SkeletalMajorities
open Catalog

def test (v : Person) (height part count included : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ (height<2*part ∨ count<2*included)

theorem alternative (a b c d : Nat) (h : 2*b≤a) :
    test «rabbi-yehoshua-b-hananyah» a b c d ↔ c/2<d := by
  simp [test] at * <;> omega

theorem different (n : Nat) (h : 0<n) :
    n+1≤2*n ∧ test «rabbi-yehoshua-b-hananyah» (2*n) (n+1) (2*n) n ∧ test «rabbi-yehoshua-b-hananyah» (2*n) n (2*n) (n+1) := by
  simp [test] at * <;> omega

end Talmud.SkeletalMajorities

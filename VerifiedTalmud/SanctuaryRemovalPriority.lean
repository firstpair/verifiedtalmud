import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 104b:13-15. Rabbi Yohanan ben Beroka minimizes delay and Rabbi Yehuda minimizes added impurity.
MODEL: Compare options by their cited primary concern alone. A pair of numbers represents waiting time and added impurity. Common liability for bringing impurity in is held fixed.
-/
namespace Talmud.SanctuaryRemovalPriority
open Catalog

def test (v : Person) (a b c d : Nat) := v=«rabbi-yohanan-b-berokah» ∧ a<c ∨ v=«rabbi-yehudah-b-ilai» ∧ b<d

theorem criterion (a b c d : Nat) :
    test «rabbi-yohanan-b-berokah» a b c d ∧ test «rabbi-yehudah-b-ilai» c d a b ↔ a<c ∧ d<b := by
  simp [test,«rabbi-yohanan-b-berokah»,«rabbi-yehudah-b-ilai»] at * <;> grind

theorem boundary (a b c d e f : Nat) (h : test «rabbi-yohanan-b-berokah» a b c d ∧ test «rabbi-yehudah-b-ilai» c d a b) (q : test «rabbi-yohanan-b-berokah» c d e f ∧ test «rabbi-yehudah-b-ilai» e f c d) :
    test «rabbi-yohanan-b-berokah» a b e f ∧ test «rabbi-yehudah-b-ilai» e f a b ∧ ¬test «rabbi-yehudah-b-ilai» a b e f := by
  simp [test,«rabbi-yohanan-b-berokah»,«rabbi-yehudah-b-ilai»] at * <;> grind

end Talmud.SanctuaryRemovalPriority

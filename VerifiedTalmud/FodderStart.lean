import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 71b:9. Rabbi Yehuda’s reading makes the start of cutting decisive before one-third growth.
MODEL: Model growth in fixed units with positive final size. Interpret reaching one third as already outside the early interval.
-/
namespace Talmud.FodderStart
open Catalog

def test (v : Person) (start full : Nat) := v=«rabbi-yehudah-b-ilai» ∧ 3*start<full

theorem exact (s n : Nat) (h : 0<n) :
    test «rabbi-yehudah-b-ilai» s n ↔ s≤(n-1)/3 := by
  simp [test] at * <;> omega

theorem lateFinish (a b n : Nat) (h : test «rabbi-yehudah-b-ilai» a n) (k : ¬test «rabbi-yehudah-b-ilai» b n) :
    a<b ∧ 3*(b-a)≥n-3*a := by
  simp [test] at * <;> omega

end Talmud.FodderStart

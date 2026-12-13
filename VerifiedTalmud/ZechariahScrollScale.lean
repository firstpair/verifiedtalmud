import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 21a:17-18. Zechariah’s scroll is unfolded to twice its width and both written faces are counted.
MODEL: Count square spans assuming two spans per cubit and one square span per world in this homily. Allow width to vary for the inverse calculation.
-/
namespace Talmud.ZechariahScrollScale
open Catalog

def test (v : Person) (w n : Nat) := v=«zechariah» ∧ (n=2*(20*2)*(2*w*2))

theorem criterion (w n : Nat) (h : test «zechariah» w n) :
    (n=3200 ↔ w=10) ∧ (n<3200 ↔ w<10) := by
  simp [test] at * <;> grind

theorem boundary (w n m : Nat) (h : test «zechariah» w n) (k : m=(20*2)*(w*2)) :
    n=4*m ∧ n-m=3*m := by
  simp [test] at * <;> grind

end Talmud.ZechariahScrollScale

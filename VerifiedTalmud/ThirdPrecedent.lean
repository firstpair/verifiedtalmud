import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 35a:7. The Gemara answers Rabbi Yehuda’s two-verse principle with three coextensive texts on matza, rejoicing and assembly.
MODEL: Count only members of this triple. Test the numerical obstacle to inference, not other possible reasons to block it.
-/
namespace Talmud.ThirdPrecedent
open Catalog

def test (v : Person) (a b c : Nat) := v=«rabbi-yehudah-b-ilai» ∧ a+b+c=2

theorem deletion (x y z : Nat) (hx : x≤1) (hy : y≤1) (hz : z≤1) :
    test «rabbi-yehudah-b-ilai» x y z ↔ (x=0 ∧ y=z ∧ z=1) ∨ (y=0 ∧ x=z ∧ z=1) ∨ (z=0 ∧ x=y ∧ y=1) := by
  simp [test] at * <;> omega

theorem repair (x y z : Nat) (h : test «rabbi-yehudah-b-ilai» x y z) :
    ¬test «rabbi-yehudah-b-ilai» (x+1) y z ∧ ¬test «rabbi-yehudah-b-ilai» x (y+1) z ∧ ¬test «rabbi-yehudah-b-ilai» x y (z+1) := by
  simp [test] at * <;> omega

end Talmud.ThirdPrecedent

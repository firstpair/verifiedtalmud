import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 7b:13-15. Rabbi Yoḥanan’s equal division is defended when the essential clause is between the holders but closer to one.
MODEL: Value the disputed part alone in doubled units and hold both hands off it. Compare equal division with a hypothetical nearer-holder award.
-/
namespace Talmud.NoteProximity
open Catalog

def test (v : Person) (half : Nat) := if v=«rabbi-yochanan-b-napacha» then half else 0

theorem invariance (x y n : Nat) (h : x+y=2*n) :
    (x=test «rabbi-yochanan-b-napacha» n ↔ y=test «rabbi-yochanan-b-napacha» n) ∧ (x≤test «rabbi-yochanan-b-napacha» n ↔ test «rabbi-yochanan-b-napacha» n≤y) := by
  simp [test] at * <;> omega

theorem proximity (n : Nat) :
    2*n-test «rabbi-yochanan-b-napacha» n=n ∧ (2*n=test «rabbi-yochanan-b-napacha» n ↔ n=0) := by
  simp [test] at * <;> omega

end Talmud.NoteProximity

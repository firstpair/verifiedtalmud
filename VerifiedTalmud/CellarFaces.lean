import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 8b:14-15. Rav Yehuda takes two full vertical rows. Rabbi Yoḥanan takes the front and top.
MODEL: Use a rectangular cross section at least two rows deep and count the corner only once.
-/
namespace Talmud.CellarFaces
open Catalog

def test (v : Person) (height depth : Nat) := if v=«rav-yehudah-b-yechezkel» then 2*height else height+depth-1

theorem equality (h d : Nat) (k : 2≤d) :
    test «rav-yehudah-b-yechezkel» h d=test «rabbi-yochanan-b-napacha» h d ↔ d=h+1 := by
  simp [test,«rav-yehudah-b-yechezkel»,«rabbi-yochanan-b-napacha»] at * <;> omega

theorem square (n : Nat) (h : 2≤n) :
    test «rav-yehudah-b-yechezkel» n n=test «rabbi-yochanan-b-napacha» n n+1 := by
  simp [test,«rav-yehudah-b-yechezkel»,«rabbi-yochanan-b-napacha»] at * <;> omega

end Talmud.CellarFaces

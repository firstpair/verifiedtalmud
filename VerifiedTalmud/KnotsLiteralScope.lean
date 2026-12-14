import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 66b:6-7. Rav Yehuda’s transmitted identification of the knots occurs after a Mishnah explaining its examples by common practice.
MODEL: For that suggested identification only, compare literal restrictions to young boys and princes with the inclusive permission. Count separately the two classes of objects and avoid any claim about efficacy.
-/
namespace Talmud.KnotsLiteralScope
open Catalog

def test (v : Person) (k p a b : Nat) := v=«rav-yehudah-b-yechezkel» ∧ (a≤k ∧ b≤p)

theorem criterion (k p a b : Nat) (h : test «rav-yehudah-b-yechezkel» k p a b) :
    k+p-(a+b)=(k-a)+(p-b) := by
  simp [test] at * <;> grind

theorem boundary (k p a b : Nat) (h : test «rav-yehudah-b-yechezkel» k p a b) :
    a+b=k+p ↔ a=k ∧ b=p := by
  simp [test] at * <;> grind

end Talmud.KnotsLiteralScope

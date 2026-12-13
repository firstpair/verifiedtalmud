import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 15a:8-9. Rabbi Yishmael transmits his father Rabbi Yose’s dates at 180, 80 and 40 years before destruction.
MODEL: Use a common increasing chronology and leave the preceding attribution challenge unresolved.
-/
namespace Talmud.ThreeTempleOffsets
open Catalog

def test (v : Person) (a b c d : Nat) := (v=«rabbi-yishmael-b-yose» ∨ v=«rabbi-yose-b-chalafta») ∧ a+180=d ∧ b+80=d ∧ c+40=d

theorem criterion (a b c d : Nat) (h : test «rabbi-yishmael-b-yose» a b c d) :
    b=a+100 ∧ c=b+40 ∧ d=c+40 := by
  simp [test,«rabbi-yishmael-b-yose»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (a b c d : Nat) (h : test «rabbi-yose-b-chalafta» a b c d) :
    test «rabbi-yishmael-b-yose» a b c d ∧ 2*c=b+d ∧ c=a+140 := by
  simp [test,«rabbi-yishmael-b-yose»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.ThreeTempleOffsets

import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 10:2:3. Rabbi Yehuda bar Pazi reports equal division in Rabbi Yose ben Hanina’s name.
MODEL: Specialize to three eligible ordinary shares before division and whole units, excluding the unresolved firstborn issue.
-/
namespace Talmud.EqualBrotherResidue
open Catalog

def test (v w : Person) (a b c t : Nat) := v=«rabbi-yehudah-b-pazi» ∧ w=«rabbi-yose-b-chanina» ∧ (a=b ∧ b=c ∧ a+b+c=t)

theorem criterion (a b c t : Nat) (h : test «rabbi-yehudah-b-pazi» «rabbi-yose-b-chanina» a b c t) :
    t=3*b ∧ t%3=0 := by
  simp [test,«rabbi-yehudah-b-pazi»,«rabbi-yose-b-chanina»] at * <;> omega

theorem boundary (a b c t : Nat) (h : test «rabbi-yehudah-b-pazi» «rabbi-yose-b-chanina» a b c t) :
    ¬∃ x y z, test «rabbi-yehudah-b-pazi» «rabbi-yose-b-chanina» x y z (t+1) := by
  rintro ⟨x,y,z,k⟩
  simp [test] at * <;> omega

end Talmud.EqualBrotherResidue

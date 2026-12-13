import VerifiedTalmud.Catalog

/-!
SOURCE: Megillah 15b:19. Rami bar Abba counts 208. Rav Naḥman bar Yitzḥak answers the 214 objection by the shorter spelling.
MODEL: Take six per vav and hold the other letters fixed. Compare addition versus omission of the internal vav only.
-/
namespace Talmud.DefectiveSpellingCount
open Catalog

def test (v : Person) (base copies total : Nat) := total=base+6*copies ∧ ((v=«rami-b-abba» ∧ total=208) ∨ (v=«rav-nahman-b-yitzhak» ∧ copies=1))

theorem criterion (b c : Nat) (h : test «rami-b-abba» b c 208) (k : test «rav-nahman-b-yitzhak» b c 208) :
    b=202 ∧ b+6*(c+1)=214 := by
  simp [test,«rami-b-abba»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (b c x : Nat) (h : test «rami-b-abba» b c 208) :
    b+6*x=214 ↔ x=c+1 := by
  simp [test,«rami-b-abba»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.DefectiveSpellingCount

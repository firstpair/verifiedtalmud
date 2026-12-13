import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 4:4:10. The report about the orphan contrasts exemption with Rabbi Akiva’s fine payable to her personally.
MODEL: For the cited case let x be a positive potential fine, y receipt by the claimant and z by anyone else. The alternative attribution to Rabbi Yose the Galilean is the reported exemption.
-/
namespace Talmud.OrphanFineRecipient
open Catalog

def test (v : Person) (x y z : Nat) := 0<x ∧ ((v=«rabbi-akiva» ∧ y=x ∧ z=0) ∨ (v=«rabbi-yose-hagelili» ∧ y+z=0))

theorem criterion (x y z : Nat) (q : test «rabbi-akiva» x y z ∨ test «rabbi-yose-hagelili» x y z) :
    z=0 ∧ (y+z=x ↔ test «rabbi-akiva» x y z) := by
  simp [test,«rabbi-akiva»,«rabbi-yose-hagelili»] at * <;> grind

theorem boundary (x y z : Nat) (q : test «rabbi-akiva» x y z) :
    test «rabbi-yose-hagelili» x z z ∧ ¬test «rabbi-yose-hagelili» x z y := by
  simp [test,«rabbi-akiva»,«rabbi-yose-hagelili»] at * <;> grind

end Talmud.OrphanFineRecipient

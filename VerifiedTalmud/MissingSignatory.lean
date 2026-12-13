import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 22a:2-4. Rabbi Zeira’s three-judge account meets Shmuel’s example of a functioning two-judge court.
MODEL: Compare possible initial panels conditional on all surviving judges signing. Ignore stronger attestations introduced later.
-/
namespace Talmud.MissingSignatory
open Catalog

def test (v : Person) (members missing signatures : Nat) := (v=«rav-zera» ∧ members=3 ∧ missing=1 ∨ v=«shmuel-(amora)» ∧ members=2 ∧ missing=0) ∧ signatures+missing=members

theorem ambiguity (n : Nat) :
    test «rav-zera» 3 1 n ∧ test «shmuel-(amora)» 2 0 n ↔ n=2 := by
  simp [test,«rav-zera»,«shmuel-(amora)»] at * <;> omega

theorem extraFact (a b n : Nat) (h : test «rav-zera» a b n ∨ test «shmuel-(amora)» a b n) :
    (test «rav-zera» a b n ↔ b=1) ∧ (test «shmuel-(amora)» a b n ↔ b=0) := by
  simp [test,«rav-zera»,«shmuel-(amora)»] at * <;> omega

end Talmud.MissingSignatory

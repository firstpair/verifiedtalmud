import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 55b:3. Shmuel derives a time condition from the entrance wording.
MODEL: Test only the temporal condition during one period of open doors, closing instant excluded.
-/
namespace Talmud.DoorOpeningBoundary
open Catalog

def test (v : Person) (o c t : Nat) := v=«shmuel-(amora)» ∧ (o≤t ∧ t<c)

theorem criterion (o c t k : Nat) (h : test «shmuel-(amora)» o c t) :
    test «shmuel-(amora)» o c (t+k) ↔ k<c-t := by
  simp [test] at * <;> grind

theorem boundary (o c t : Nat) :
    test «shmuel-(amora)» o c t ∧ ¬test «shmuel-(amora)» o c (t+1) ↔ o≤t ∧ c=t+1 := by
  simp [test] at * <;> grind

end Talmud.DoorOpeningBoundary

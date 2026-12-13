import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 4:8:2. The elder Ḥiyya asks about rings following the school’s vine supports. Further questions concern marble for walls and window fittings.
MODEL: Treat these as open analogies. Compare assignment alone with actual installation on already earmarked objects, leaving the exact use of the rings unresolved.
-/
namespace Talmud.AssignedFittingsQuestion
open Catalog

def test (v : Person) (assignmentEnough : Prop) (rings slabs frames attached total : Nat) := v=«rabbi-chiyya» ∧ attached≤rings+slabs+frames ∧ (assignmentEnough ∧ total=rings+slabs+frames ∨ ¬assignmentEnough ∧ total=attached)

theorem criterion (r s f a i t : Nat) (_h : test «rabbi-chiyya» True r s f a i) (_k : test «rabbi-chiyya» False r s f a t) :
    i=t ↔ r+s+f=a := by
  simp [test] at * <;> grind

theorem boundary (r s f a i t : Nat) (_h : test «rabbi-chiyya» True r s f a i) (_k : test «rabbi-chiyya» False r s f a t) (k : Nat) :
    test «rabbi-chiyya» False r s f (a+k) i ↔ k=i-t := by
  simp [test] at * <;> grind

end Talmud.AssignedFittingsQuestion

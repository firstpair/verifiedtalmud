import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 122b:10-14. Rav divides the list at the words after its kinds, including the additional species.
MODEL: Count eight entries in order starting at one. Compare Rav’s block after three with the four in the Mishnah, holding the contested last entry separate.
-/
namespace Talmud.ReptileListDivision
open Catalog

def test (v : Person) (i : Nat) := v=«rav» ∧ (3<i ∧ i≤8)

theorem criterion (i : Nat) :
    test «rav» i ∧ ¬(4≤i ∧ i≤7) ↔ i=8 := by
  simp [test] at * <;> grind

theorem boundary (i k : Nat) (h : test «rav» i) :
    test «rav» (i+k) ↔ k≤8-i := by
  simp [test] at * <;> grind

end Talmud.ReptileListDivision

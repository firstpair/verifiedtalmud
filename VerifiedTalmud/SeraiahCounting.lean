import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 1:2:5. The count featuring Seraiah includes two priests, seven attendants, sixty people and one official. The variant replaces two priests by three guards.
MODEL: Hold the shared groups constant and assume disjoint roles in each reckoning.
-/
namespace Talmud.SeraiahCounting
open Catalog

def test (v : Person) (attendants people official count : Nat) := v=«seraiah-the-chief-priest» ∧ count=2+attendants+people+official

theorem criterion (a p o t : Nat) (h : test «seraiah-the-chief-priest» a p o t) :
    3+a+p+o=t+1 ∧ (3+a+p+o=71 ↔ t=70) := by
  simp [test] at * <;> grind

theorem boundary (p o : Nat) (h : test «seraiah-the-chief-priest» 7 p o 70) :
    (p=60 ↔ o=1) ∧ (o=0 → p=61) := by
  simp [test] at * <;> grind

end Talmud.SeraiahCounting

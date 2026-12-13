import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 103b:19. Rabbi Hiyya distributes five books and six orders among pupils for peer teaching.
MODEL: Assume distinct pupils, one initial unit each. Count later pupil-unit acquisitions separately for each of the two groups under full mutual instruction.
-/
namespace Talmud.HiyyaTeachingAllocation
open Catalog

def test (v : Person) (b o : Nat) := v=«rabbi-chiyya» ∧ (b=5 ∧ o=6)

theorem criterion (b o : Nat) (h : test «rabbi-chiyya» b o) :
    b*(b-1)+o*(o-1)=50 := by
  simp [test] at h <;> obtain ⟨rfl,rfl⟩ := h <;> decide

theorem boundary (b o x : Nat) (h : test «rabbi-chiyya» b o) (q : x+b+o=(b+o)*(b+o)) :
    x=b*(b-1)+o*(o-1)+60 := by
  simp [test] at h <;> obtain ⟨rfl,rfl⟩ := h <;> omega

end Talmud.HiyyaTeachingAllocation

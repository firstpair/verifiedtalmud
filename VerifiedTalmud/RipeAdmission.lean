import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 100b:17-18. Rabbi Yose bar Ḥanina locates Rabbi Meir’s oath requirement in grapes ready for harvest.
MODEL: Restrict to homogeneous attached crops and other oath prerequisites satisfied. Model positive partial admission.
-/
namespace Talmud.RipeAdmission
open Catalog

def test (v : Person) (claim admitCount : Nat) (ripe : Prop) := v=«rabbi-meir» ∧ ripe ∧ 0<admitCount ∧ admitCount<claim

theorem possible (n : Nat) (r : Prop) :
    (∃ a, test «rabbi-meir» n a r) ↔ r ∧ 2≤n := by
  constructor
  · rintro ⟨a,h⟩; exact ⟨h.2.1,by unfold test at h; omega⟩
  · intro h; exact ⟨1,rfl,h.1,by decide,h.2⟩

theorem complement (n a : Nat) (p : test «rabbi-meir» n a True) :
    test «rabbi-meir» n (n-a) True ∧ (n-a=a ↔ n=2*a) := by
  simp [test] at * <;> omega

end Talmud.RipeAdmission

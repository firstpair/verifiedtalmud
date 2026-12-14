import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 109a:9-10. The baraita supporting Rav Ashi distinguishes a return during minority from cases with maturity before death.
MODEL: Take the initial divorce as complete. In the first opinion permit the levirate branch if already mature on return or reaching maturity while with him. Exclude coincident maturity and death.
-/
namespace Talmud.MaturityAndReturn
open Catalog

def test (v : Person) (r m d : Nat) := v=«rav-ashi» ∧ (r<d ∧ (m≤r ∨ r<m ∧ m<d))

theorem criterion (r m d : Nat) :
    test «rav-ashi» r m d ↔ max r m<d := by
  simp [test] at * <;> grind

theorem boundary (r m d k : Nat) (h : test «rav-ashi» r m d) :
    test «rav-ashi» (r+k) m d ↔ k<d-r := by
  simp [test] at * <;> grind

end Talmud.MaturityAndReturn

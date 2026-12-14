import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 20:5:2. Rabbi Jacob bar Idi reports an earlier question about indirect movement of bedding straw.
MODEL: Prior sleep gives bedding status. Compare two possible answers for indirect handling without resolving the question or specifying the exact limb.
-/
namespace Talmud.StrawUseStatus
open Catalog

def test (v : Person) (p i d : Prop) := v=«rabbi-yaakov-b-idi» ∧ (p ∨ i ∧ d)

theorem criterion (p i : Prop) :
    test «rabbi-yaakov-b-idi» p i True ∧ ¬test «rabbi-yaakov-b-idi» p i False ↔ ¬p ∧ i := by
  simp [test] at * <;> grind

theorem boundary (p d : Prop) :
    (test «rabbi-yaakov-b-idi» p True d ↔ test «rabbi-yaakov-b-idi» p False d) ↔ p ∨ ¬d := by
  simp [test] at * <;> grind

end Talmud.StrawUseStatus

import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 22a:8-9. Ashi applies the exception for testimony open to women to a witness disqualified under rabbinic law.
MODEL: Hold all other qualifications fixed and vary the forum and this one disqualification.
-/
namespace Talmud.RabbinicWitnessException
open Catalog

def test (v : Person) (exceptionForum disqualified : Prop) := v=«rav-ashi» ∧ (disqualified → exceptionForum)

theorem criterion (d : Prop) :
    test «rav-ashi» True d ∧ ¬test «rav-ashi» False d ↔ d := by
  simp [test] at * <;> grind

theorem boundary (e : Prop) :
    (test «rav-ashi» e True ↔ test «rav-ashi» e False) ↔ e := by
  simp [test] at * <;> grind

end Talmud.RabbinicWitnessException

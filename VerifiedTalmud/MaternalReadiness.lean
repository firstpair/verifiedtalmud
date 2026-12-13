import VerifiedTalmud.Catalog

/-!
SOURCE: Beitzah 6a:10-13. Rav distinguishes the calf from the chick through prior readiness via the mother.
MODEL: Test the proposed extension to a second form of readiness, not attributed directly to Rav after his silence.
-/
namespace Talmud.MaternalReadiness
open Catalog

def test (v : Person) (h d e : Prop) := v=«rav» ∧ (h ∨ e ∧ d)

theorem criterion (h d : Prop) :
    test «rav» h d True ∧ ¬test «rav» h d False ↔ ¬h ∧ d := by
  simp [test] at * <;> grind

theorem boundary (h e : Prop) :
    (test «rav» h True e ↔ test «rav» h False e) ↔ h ∨ ¬e := by
  simp [test] at * <;> grind

end Talmud.MaternalReadiness

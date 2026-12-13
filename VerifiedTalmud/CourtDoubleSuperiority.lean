import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 36a:2-4. Shmuel challenges Rav’s decree account with the requirement that a rescinding court exceed its predecessor in wisdom and number.
MODEL: Model the necessary two-coordinate condition for this objection alone. Strict rankings in wisdom and membership sizes use whole units. No actual comparison of named courts is assumed.
-/
namespace Talmud.CourtDoubleSuperiority
open Catalog

def test (v w : Person) (a b c d : Nat) := v=«shmuel-(amora)» ∧ w=«rav» ∧ (a<c ∧ b<d)

theorem criterion (a b c d e f : Nat) (p : test «shmuel-(amora)» «rav» a b c d) (q : test «shmuel-(amora)» «rav» c d e f) :
    a+2≤e ∧ b+2≤f ∧ test «shmuel-(amora)» «rav» a b e f := by
  simp [test,«shmuel-(amora)»,«rav»] at * <;> grind

theorem boundary (a b c d : Nat) :
    test «shmuel-(amora)» «rav» a b c d ∧ ¬test «shmuel-(amora)» «rav» a b c (d-1) ↔ a<c ∧ d=b+1 := by
  simp [test,«shmuel-(amora)»,«rav»] at * <;> omega

end Talmud.CourtDoubleSuperiority

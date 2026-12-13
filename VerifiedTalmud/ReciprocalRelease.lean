import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 100a:9. Rava reads the mixed sons’ mutual release as compelled because neither marriage route is secure.
MODEL: Each release covers only the world in which its issuer owns the other. Seek coverage under either identity assignment.
-/
namespace Talmud.ReciprocalRelease
open Catalog

def test (v : Person) (first second world : Prop) := v=«rava» ∧ ((world → first) ∧ (¬world → second))

theorem certainty (a b : Prop) :
    (test «rava» a b True ∧ test «rava» a b False) ↔ a ∧ b := by
  simp [test] at * <;> grind

theorem ambiguity (a b : Prop) :
    ¬(test «rava» a b True ↔ test «rava» a b False) ↔ ¬(a ↔ b) := by
  simp [test] at * <;> grind

end Talmud.ReciprocalRelease

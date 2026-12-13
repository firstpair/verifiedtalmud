import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 84b:5-7. Abaye and Rava give distinct reasons a theoretically available route does not establish registration.
MODEL: Isolate the disputed route, assuming no other obstacle. Flags for possible fracture and loss of sacred material respectively model the two explanations of the prohibition. No practical procedure is inferred.
-/
namespace Talmud.MarrowRegistrationObjection
open Catalog

def test (v : Person) (f l : Prop) := v=«abaye» ∧ ¬f ∨ v=«rava» ∧ ¬l

theorem criterion (f l : Prop) :
    (test «abaye» f l ↔ test «rava» f l) ↔ (f ↔ l) := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (f l : Prop) :
    ¬test «abaye» f l ∧ test «rava» f l ↔ f ∧ ¬l := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.MarrowRegistrationObjection

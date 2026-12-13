import VerifiedTalmud.Catalog

namespace Talmud.BirthCriteria
open Catalog
set_option autoImplicit false

def possible (p : Person) (first opens : Prop) :=
  (first ∧ opens) ∨ (p = «rabbi-tarfon» ∧ (first ∨ opens))
def definite (p : Person) (first opens : Prop) :=
  p = «rabbi-akiva» ∧ first ∧ opens

theorem gap (f o : Prop) :
    possible «rabbi-tarfon» f o ∧ ¬definite «rabbi-akiva» f o ↔ (f ↔ ¬o) := by
  have distinct : «rabbi-tarfon» ≠ «rabbi-akiva» := by decide
  unfold possible definite at *
  grind

theorem complementary (f o : Prop) :
    (possible «rabbi-tarfon» f o ∧ possible «rabbi-tarfon» (¬f) (¬o)) ↔
    ¬definite «rabbi-akiva» f o ∧ ¬definite «rabbi-akiva» (¬f) (¬o) := by
  have distinct : «rabbi-tarfon» ≠ «rabbi-akiva» := by decide
  unfold possible definite at *
  grind

end Talmud.BirthCriteria

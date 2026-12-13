import VerifiedTalmud.Catalog

namespace Talmud.FlaxTests
open Catalog
set_option autoImplicit false

/- Use the exceptional material class, not empirical flame measurements. -/
def flame (p : Person) (flax : Bool) :=
  p = «rebbi-simeon-b-rav-isaac» ∧ flax = true

def roof (p : Person) (flax : Bool) :=
  p = «rabbi-shimon-b-elazar» ∧ flax = false

theorem exclusive (f : Bool) :
    flame «rebbi-simeon-b-rav-isaac» f ↔ ¬roof «rabbi-shimon-b-elazar» f := by
  cases f <;> simp [flame,roof]

theorem pair (a b : Bool) :
    ((flame «rebbi-simeon-b-rav-isaac» a ∨ flame «rebbi-simeon-b-rav-isaac» b) ∧
     (roof «rabbi-shimon-b-elazar» a ∨ roof «rabbi-shimon-b-elazar» b)) ↔ a≠b := by
  cases a <;> cases b <;> simp [flame,roof]

def bandagePure (p : Person) (bandage oil comparable : Prop) :=
  p = «simeon-b-the-nazir» ∧ (bandage ∨ oil ∧ comparable)

theorem oil_question (b o : Prop) :
    bandagePure «simeon-b-the-nazir» b o True ∧
    ¬bandagePure «simeon-b-the-nazir» b o False ↔ o ∧ ¬b := by
  unfold bandagePure
  grind

end Talmud.FlaxTests

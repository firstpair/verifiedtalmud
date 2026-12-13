import VerifiedTalmud.Catalog

namespace Talmud.EngagementFeast
open Catalog
set_option autoImplicit false

/-! Contrast the report about Friday with its subsequent gloss.
No blanket permission for a feast on the Ninth of Av follows. -/
inductive Occasion where | friday | ninth
def witness : Occasion → Person
  | .friday => «rebbi-abba-b-cohen»
  | .ninth => «shmuel-(amora)»

def status (o : Occasion) (feast : Bool) : Option Bool :=
  match o, feast with
  | _, false => some true
  | .friday, true => some false
  | .ninth, true => none

theorem act (o : Occasion) (f : Bool) :
    status o f = some true ↔ f = false := by
  cases o <;> cases f <;> decide

theorem limit (o : Occasion) :
    status o true = none ↔ witness o = «shmuel-(amora)» := by
  cases o <;> decide

theorem distinguish (o : Occasion) :
    status o false ≠ status o true ∧ status o true ≠ none ↔
      witness o = «rebbi-abba-b-cohen» := by
  cases o <;> decide

theorem cannot_identify :
    ¬ ∃ f : Option Bool → Person, ∀ o, f (status o false) = witness o := by
  rintro ⟨f,h⟩
  exact (by decide : «shmuel-(amora)» ≠ «rebbi-abba-b-cohen»)
    ((h .ninth).symm.trans (h .friday))

def consistent (forestall permanent : Prop) :=
  forestall ∧ (forestall → ¬permanent)

theorem temporary (p : Prop) :
    (∃ f, consistent f p) ↔ ¬p := by
  constructor
  · rintro ⟨f,a,b⟩
    exact b a
  · exact fun n => ⟨True,trivial,fun _ => n⟩

end Talmud.EngagementFeast

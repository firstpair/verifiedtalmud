import VerifiedTalmud.Catalog

namespace Talmud.BreachLogic
open Catalog
set_option autoImplicit false

def position (p : Person) (now future : Prop) :=
  (p = «rabbi-yehudah-b-ilai» ∧ now ∧ ¬future) ∨
  (p = «rabbi-yose-b-chalafta» ∧ (now → future) ∧ (¬future → ¬now))

theorem exhaustive (a b : Prop) :
    position «rabbi-yehudah-b-ilai» a b ↔ ¬position «rabbi-yose-b-chalafta» a b := by
  simp [position,show «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» by decide,show «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» by decide]
  grind

theorem no_converse :
    ∃ a b : Prop, position «rabbi-yose-b-chalafta» a b ∧ ¬(b → a) := by
  exact ⟨False,True,.inr ⟨rfl,fun _ => trivial,fun _ => id⟩,fun h => h trivial⟩

end Talmud.BreachLogic

import VerifiedTalmud.Catalog

namespace Talmud.IntentFitness
open Catalog
set_option autoImplicit false

def possible (p : Person) (e a b c : Prop) := p=«rava» ∧ (e → a ∧ b ∧ c)

theorem free (a b c : Prop) : (possible «rava» True a b c ∧ possible «rava» False a b c) ↔ a ∧ b ∧ c := by
  unfold possible at *
  grind

theorem missing (e a b c : Prop) (x : possible «rava» e a b c) (y : ¬a ∨ ¬b ∨ ¬c) : ¬e ∧ ¬possible «rava» (¬e) a b c := by
  unfold possible at *
  grind

end Talmud.IntentFitness

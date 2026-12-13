import VerifiedTalmud.Catalog

namespace Talmud.LoafRemainder
open Catalog
set_option autoImplicit false

def liable (p : Person) (affirmative : Prop) :=
  (p = «rabbi-akiva» ↔ affirmative)

theorem reversal (p : Person) (f : Prop) :
    (liable p (¬f) ↔ ¬liable p f) ∧ (liable p f ↔ liable «rabbi-akiva» f) ↔ p = «rabbi-akiva» := by
  unfold liable
  grind

theorem hidden (x : Person) (other : x ≠ «rabbi-akiva») :
    (∃ f : Prop, liable «rabbi-akiva» f ∧ ¬liable x f) ∧
    (∃ f : Prop, liable x f ∧ ¬liable «rabbi-akiva» f) := by
  exact ⟨⟨True,by simp [liable,other]⟩,⟨False,by simp [liable,other]⟩⟩

end Talmud.LoafRemainder

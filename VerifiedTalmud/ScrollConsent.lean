import VerifiedTalmud.Catalog

namespace Talmud.ScrollConsent
open Catalog
set_option autoImplicit false

def voluntary (p : Person) (t a b : Prop) := p=«shmuel-(amora)» ∧ (t ∧ a ∧ b)

theorem contrast (t a : Prop) : (¬ voluntary «shmuel-(amora)» t a False ∧ voluntary «shmuel-(amora)» t a True) ↔ t ∧ a := by
  unfold voluntary at *
  grind

theorem indeterminate (f : Prop) : (∀ a b : Prop, a → b → (voluntary «shmuel-(amora)» True a b ↔ (a ∧ b ∨ f))) ∧ ((voluntary «shmuel-(amora)» True True False ↔ (True ∧ False ∨ f)) ↔ ¬f) := by
  unfold voluntary
  constructor
  · intro a b x y
    grind
  · grind

end Talmud.ScrollConsent

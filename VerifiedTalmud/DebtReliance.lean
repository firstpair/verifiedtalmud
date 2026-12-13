import VerifiedTalmud.Catalog

namespace Talmud.DebtReliance
open Catalog
set_option autoImplicit false

def confidence (p : Person) (f e : Prop) := p=«shmuel-(amora)» ∧ (¬f ∨ ¬e)

theorem first (f e : Prop) (x : e) : confidence «shmuel-(amora)» f e ↔ ¬f := by
  unfold confidence at *
  grind

theorem second (f e g h : Prop) (a : confidence «shmuel-(amora)» f e) (b : ¬confidence «shmuel-(amora)» g h) (k : g → f) : ¬e ∧ h ∧ f ∧ g := by
  unfold confidence at *
  grind

end Talmud.DebtReliance

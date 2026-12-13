import VerifiedTalmud.Catalog

namespace Talmud.CollectorStatus
open Catalog
set_option autoImplicit false

def exceptionCase (p : Person) (f a : Prop) := p=«shmuel-(amora)» ∧ ¬f ∨ p=«rabbi-yannai» ∧ ¬a

theorem split (f a : Prop) : (exceptionCase «shmuel-(amora)» f a ∧ ¬exceptionCase «rabbi-yannai» f a) ↔ ¬f ∧ a := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-yannai» := by decide
  unfold exceptionCase at *
  grind

theorem agreement (f a : Prop) : (exceptionCase «shmuel-(amora)» f a ↔ exceptionCase «rabbi-yannai» f a) ↔ (f ↔ a) := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-yannai» := by decide
  unfold exceptionCase at *
  grind

end Talmud.CollectorStatus

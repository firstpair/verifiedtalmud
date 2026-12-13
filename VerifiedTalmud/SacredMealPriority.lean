import VerifiedTalmud.Catalog

namespace Talmud.SacredMealPriority
open Catalog
set_option autoImplicit false

def interrupt (speaker : Person) (c p l : Prop) := speaker=«shmuel-(amora)» ∧ (c ∧ (p ∨ l))

theorem all (c : Prop) : (interrupt «shmuel-(amora)» c True False ∧ interrupt «shmuel-(amora)» c False True) ↔ c := by
  unfold interrupt at *
  grind

theorem overlap (c a b : Prop) : (interrupt «shmuel-(amora)» c a b ∧ ¬ interrupt «shmuel-(amora)» c a False) ↔ c ∧ ¬a ∧ b := by
  unfold interrupt at *
  grind

end Talmud.SacredMealPriority

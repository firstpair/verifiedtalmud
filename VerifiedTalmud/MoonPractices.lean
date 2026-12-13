import VerifiedTalmud.Catalog

namespace Talmud.MoonPractices
open Catalog
set_option autoImplicit false

def formal (p : Person) (t : Prop) := p=«peleimu» ∧ ¬t ∨ p=«shmuel-(amora)» ∧ t

theorem opposite (t : Prop) : (formal «peleimu» t ↔ ¬formal «shmuel-(amora)» t) ∧ (formal «shmuel-(amora)» t ↔ t) := by
  have distinct : «peleimu» ≠ «shmuel-(amora)» := by decide
  unfold formal at *
  grind

theorem compare (t u : Prop) (h : formal «shmuel-(amora)» t) (y : formal «peleimu» u) : ¬(t ↔ u) ∧ ¬formal «shmuel-(amora)» u := by
  have distinct : «peleimu» ≠ «shmuel-(amora)» := by decide
  unfold formal at *
  grind

end Talmud.MoonPractices

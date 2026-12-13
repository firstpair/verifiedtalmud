import VerifiedTalmud.Catalog

namespace Talmud.UnlockedDoor
open Catalog
set_option autoImplicit false

def test (p : Person) (f d : Prop) := p=«rav» ∧ f ∨ p=«shmuel-(amora)» ∧ d

theorem distinction (f d : Prop) (x : d → f) : ¬(test «rav» f d ↔ test «shmuel-(amora)» f d) ↔ f ∧ ¬d := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold test at *
  grind

theorem locking (f d l : Prop) (h : d → f) : (test «rav» f d ∧ test «shmuel-(amora)» f d ∧ ¬l) ↔ d ∧ ¬l := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold test at *
  grind

end Talmud.UnlockedDoor

import VerifiedTalmud.Catalog

namespace Talmud.UpperRoofCriterion
open Catalog
set_option autoImplicit false

def contrast (p : Person) (h : Nat) (s : Prop) := p=«shmuel-(amora)» ∧ (10≤h ∧ ¬s)

theorem counter (h : Nat) (s : Prop) (x : contrast «shmuel-(amora)» h s) : ¬(h<10) ∧ ¬(s ↔ 10≤h) := by
  unfold contrast at *
  grind

theorem persist (h d : Nat) (s : Prop) (x : contrast «shmuel-(amora)» h s) : contrast «shmuel-(amora)» (h+d) s ∧ ¬contrast «shmuel-(amora)» (h+d) True := by
  unfold contrast at *
  grind

end Talmud.UpperRoofCriterion

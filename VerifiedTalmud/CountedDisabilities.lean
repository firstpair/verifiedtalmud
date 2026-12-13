import VerifiedTalmud.Catalog

namespace Talmud.CountedDisabilities
open Catalog
set_option autoImplicit false

def exceptionCase (p : Person) (b s t : Prop) := p=«rabbi-yirmeyah» ∧ ((b ∧ ¬s → t) ∧ (s → ¬t))

theorem distinguish (b s t : Prop) (h : exceptionCase «rabbi-yirmeyah» b s t) (x : b) : (t ↔ ¬s) ∧ (¬t ↔ s) := by
  unfold exceptionCase at *
  grind

theorem insufficient (b s t : Prop) (h : exceptionCase «rabbi-yirmeyah» b s t) (x : b) (y : t) : ¬s ∧ ¬exceptionCase «rabbi-yirmeyah» b s False := by
  unfold exceptionCase at *
  grind

end Talmud.CountedDisabilities

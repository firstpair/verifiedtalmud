import VerifiedTalmud.Catalog

namespace Talmud.UniversalMortality
open Catalog
set_option autoImplicit false

def reply (p : Person) (a f : Prop) := p=«rav» ∧ (a ∧ f)

theorem mortality (a f : Prop) (h : reply «rav» a f) : ¬(f → False) ∧ (a ↔ f) := by
  unfold reply at *
  grind

theorem inference (a f : Prop) (h : reply «rav» a f) : ¬∃ g : Prop → Prop, g a ∧ ¬g f := by
  rintro ⟨g,x,y⟩
  have z := (mortality a f h).2
  exact y ((propext z) ▸ x)

end Talmud.UniversalMortality

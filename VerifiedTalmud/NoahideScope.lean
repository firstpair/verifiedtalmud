import VerifiedTalmud.Catalog

namespace Talmud.NoahideScope
open Catalog
set_option autoImplicit false

def includes (p : Person) (h l b : Prop) := p=«rabbi-hanina-b-gamliel» ∧ (l ∨ (h ∧ b))

theorem addition (l b : Prop) : (includes «rabbi-hanina-b-gamliel» True l b ∧ ¬includes «rabbi-hanina-b-gamliel» False l b) ↔ b ∧ ¬l := by
  unfold includes at *
  grind

theorem overlap (h : Prop) : includes «rabbi-hanina-b-gamliel» h True True ∧ ¬includes «rabbi-hanina-b-gamliel» h False False := by
  unfold includes at *
  grind

end Talmud.NoahideScope

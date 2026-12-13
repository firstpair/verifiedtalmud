import VerifiedTalmud.Catalog

namespace Talmud.SkillReports
open Catalog
set_option autoImplicit false

def initial (p : Person) (r k h : Prop) := p=«ravina-(i)» ∧ ((r ∧ h) ∨ (¬r ∧ k))

theorem either (k h : Prop) : (initial «ravina-(i)» True k h ∨ initial «ravina-(i)» False k h) ↔ k ∨ h := by
  unfold initial at *
  grind

theorem consensus (k h : Prop) : (initial «ravina-(i)» True k h ∧ initial «ravina-(i)» False k h) ↔ k ∧ h := by
  unfold initial at *
  grind

end Talmud.SkillReports

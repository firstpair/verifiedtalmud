import VerifiedTalmud.Catalog

namespace Talmud.PeacePrecedent
open Catalog
set_option autoImplicit false

def permit (p : Person) (g h : Prop) := p=«rabbi-ammi» ∧ (g ∧ ¬h)

theorem retraction (g h : Prop) : (permit «rabbi-ammi» g False ∧ ¬ permit «rabbi-ammi» g h) ↔ g ∧ h := by
  unfold permit at *
  grind

theorem silence (g h : Prop) : (¬ permit «rabbi-ammi» g h ∧ ¬h) ↔ ¬g ∧ ¬h := by
  unfold permit at *
  grind

end Talmud.PeacePrecedent

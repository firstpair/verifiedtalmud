import VerifiedTalmud.Catalog

namespace Talmud.AchsahComplaint
open Catalog
set_option autoImplicit false

def complaint (p : Person) (g c t : Prop) := p=«achsah» ∧ ((¬g → c) ∧ t)

theorem household (g c t : Prop) (h : complaint «achsah» g c t) (n : ¬g) : c ∧ t := by
  unfold complaint at *
  grind

theorem asymmetry (g c t : Prop) (h : complaint «achsah» g c t) : (¬c → g) ∧ complaint «achsah» True True t := by
  unfold complaint at *
  grind

end Talmud.AchsahComplaint

import VerifiedTalmud.Catalog

namespace Talmud.PrisonMeasure
open Catalog
set_option autoImplicit false

def water (p : Person) (r h d : Nat) := p=«rabbi-akiva» ∧ (r=h+h ∧ h<d)

theorem short (r h d : Nat) (x : water «rabbi-akiva» r h d) (w : Nat) : r<d+d ∧ h<d+w := by
  unfold water at *
  grind

theorem unknown : water «rabbi-akiva» 8 4 5 ∧ water «rabbi-akiva» 8 4 9 := by
  unfold water at *
  grind

end Talmud.PrisonMeasure

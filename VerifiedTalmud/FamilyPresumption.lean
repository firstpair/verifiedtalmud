import VerifiedTalmud.Catalog

namespace Talmud.FamilyPresumption
open Catalog
set_option autoImplicit false

def majority (p : Person) (h o : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (o<h)

theorem presumption (h o : Nat) (x : majority «rabbi-yochanan-b-napacha» h o) : h+h>h+o ∧ h>0 := by
  unfold majority at *
  grind

theorem fragility (h o : Nat) (x : majority «rabbi-yochanan-b-napacha» h o) : ¬majority «rabbi-yochanan-b-napacha» h (o+1) ↔ h=o+1 := by
  unfold majority at *
  grind

end Talmud.FamilyPresumption

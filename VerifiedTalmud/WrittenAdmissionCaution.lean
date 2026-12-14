import VerifiedTalmud.Catalog

namespace Talmud.WrittenAdmissionCaution
open Catalog
set_option autoImplicit false

def cautious (p : Person) (n : Nat) (a : Prop) := p=«rav» ∧ ((n=2 ∨ (n=3 ∧ ¬a)) ∧ a)

theorem third (a : Prop) : ¬cautious «rav» 3 False ∧ (cautious «rav» 2 a ↔ a) := by
  unfold cautious at *
  grind

theorem necessary (n : Nat) (a : Prop) (h : cautious «rav» n a) : n<3 ∧ a := by
  unfold cautious at *
  grind

end Talmud.WrittenAdmissionCaution

import VerifiedTalmud.Catalog

namespace Talmud.ExpertQualification
open Catalog
set_option autoImplicit false

def eligible (p : Person) (e c : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (e ∧ ¬c)

theorem distinction (e : Prop) : (eligible «rabbi-yochanan-b-napacha» e False ∧ ¬ eligible «rabbi-yochanan-b-napacha» e True) ↔ e := by
  unfold eligible at *
  grind

theorem inference (e c : Prop) (x : ¬ eligible «rabbi-yochanan-b-napacha» e c) : (e → c) ∧ (¬c → ¬e) := by
  unfold eligible at *
  grind

end Talmud.ExpertQualification

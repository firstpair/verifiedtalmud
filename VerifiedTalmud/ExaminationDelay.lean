import VerifiedTalmud.Catalog

namespace Talmud.ExaminationDelay
open Catalog
set_option autoImplicit false

def threshold (p : Person) (e i t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (e+i≤t)

theorem vary (e i t d : Nat) (x : threshold «rabbi-yochanan-b-napacha» e i t) (y : i<d) : ¬threshold «rabbi-yochanan-b-napacha» e d t ↔ t-(e+i)<d-i := by
  unfold threshold at *
  grind

theorem localOnly (e i t : Nat) : (threshold «rabbi-yochanan-b-napacha» e 0 t ∧ ¬threshold «rabbi-yochanan-b-napacha» e i t) ↔ e≤t ∧ t-e<i := by
  unfold threshold at *
  grind

end Talmud.ExaminationDelay

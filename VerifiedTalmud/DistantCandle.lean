import VerifiedTalmud.Catalog

namespace Talmud.DistantCandle
open Catalog
set_option autoImplicit false

def visible (p : Person) (v n : Prop) := p=«rav» ∧ v ∧ n

theorem challenge (v n a : Prop) : visible «rav» v n ∧ ¬(v ∧ a) ↔ v ∧ n ∧ ¬a := by
  unfold visible at *
  grind

theorem dim (v n : Prop) (x : v) : (¬visible «rav» v n ↔ ¬n) ∧ ¬visible «rav» (¬v) n := by
  unfold visible at *
  grind

end Talmud.DistantCandle

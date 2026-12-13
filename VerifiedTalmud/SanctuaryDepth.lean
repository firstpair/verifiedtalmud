import VerifiedTalmud.Catalog

namespace Talmud.SanctuaryDepth
open Catalog
set_option autoImplicit false

def greater (p : Person) (v a : Prop) := p=«rabbi-yehudah-b-ilai» ∧ v ∧ a

theorem gap (v a : Prop) : v ∧ ¬greater «rabbi-yehudah-b-ilai» v a ↔ v ∧ ¬a := by
  unfold greater at *
  grind

theorem locations (v a : Prop) (h : a → v) : (greater «rabbi-yehudah-b-ilai» v a ↔ v) ↔ (a ↔ v) := by
  unfold greater at *
  grind

end Talmud.SanctuaryDepth

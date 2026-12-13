import VerifiedTalmud.Catalog

namespace Talmud.DoublePrecedent
open Catalog
set_option autoImplicit false

def inference (p : Person) (a t g : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬a ∧ (g → a ∨ t))

theorem required (a t g : Prop) (x : inference «rabbi-yehudah-b-ilai» a t g) (h : g) : t ∧ ¬a := by
  unfold inference at *
  grind

theorem blocked (a t g : Prop) (x : inference «rabbi-yehudah-b-ilai» a t g) (h : ¬t) : ¬g ∧ ¬a := by
  unfold inference at *
  grind

end Talmud.DoublePrecedent

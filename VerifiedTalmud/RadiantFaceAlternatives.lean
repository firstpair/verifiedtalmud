import VerifiedTalmud.Catalog

namespace Talmud.RadiantFaceAlternatives
open Catalog
set_option autoImplicit false

def answer (p : Person) (w l h s : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (¬w ∧ ¬l ∧ ¬h ∧ s)

theorem nonexhaustive (w l h s : Prop) (x : answer «rabbi-yehudah-b-ilai» w l h s) : ¬(s → w ∨ l ∨ h) := by
  unfold answer at *
  grind

theorem event (w l h s : Prop) (x : answer «rabbi-yehudah-b-ilai» w l h s) (c : Prop) (k : c) : ¬(c → w) ∧ (c ∧ s) := by
  unfold answer at *
  grind

end Talmud.RadiantFaceAlternatives

import VerifiedTalmud.Catalog

namespace Talmud.TaviException
open Catalog
set_option autoImplicit false

def exceptional (p : Person) (a e : Prop) := p=«tavi» ∧ (a ∧ (¬e → ¬a))

theorem reconcile (a e : Prop) (x : exceptional «tavi» a e) : e ∧ ¬exceptional «tavi» a False := by
  unfold exceptional at *
  grind

theorem generalize (a e : Prop) (x : exceptional «tavi» a e) (b : Prop) : ¬(a → ¬e) ∧ exceptional «tavi» a (e ∨ b) := by
  unfold exceptional at *
  grind

end Talmud.TaviException
